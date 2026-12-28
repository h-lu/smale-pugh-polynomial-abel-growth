module

public import SmalePugh.Proof.LegRegular
import Mathlib.Tactic.FieldSimp

/-!
# Transport of a height path to the original time of the polynomial field
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Compress
open Support Support.Flow Support.Lens Support.Compression Support.Planar
@[expose] public section

variable {σ e δ s a h ε : ℝ} {o : Bool} {f g : BiPoly}

theorem flight_clock {T : ℝ} (hT : 0 < T) {w : ℝ → ℝ} {x : ℝ → Plane}
    (hc : ContinuousOn w (Icc 0 T)) (hp : ∀ s ∈ Icc 0 T, 0 ≤ w s)
    (hp' : ∀ s ∈ Ioo 0 T, 0 < w s)
    (hd : ∀ s ∈ Icc 0 T, HasDerivWithinAt x
      (w s • σ • field f g (x s)) (Icc 0 T) s) :
    ∃ t, 0 < t ∧ ∃ z, Follows (fun _ x => σ • field f g x) 0 t (z 0) z ∧
      z 0 = x 0 ∧ z t = x T ∧ ∀ r ∈ Icc 0 t, ∃ s ∈ Icc 0 T, z r = x s ∧
        (r ∈ Ioo 0 t → s ∈ Ioo 0 T) := by
  have hF := (continuous_const (y := σ)).smul (field_smooth f g).continuous
  have hs (s) (h : s ∈ Icc 0 T) (hn : s ∉ ({0,T} : Set ℝ)) : 0 < w s := by
    simp at hn
    exact hp' _ ⟨h.1.lt_of_ne (Ne.symm hn.1),h.2.lt_of_ne hn.2⟩
  obtain ⟨t,φ,z,ht,hm,hi,h₀,h₁,hz,he⟩ := slow_clock hT hF hc hp (Set.finite_singleton T |>.insert 0) hs hd
  have ha := left_mem_Icc.mpr hT.le
  have hb := right_mem_Icc.mpr hT.le
  refine ⟨t,ht,z,hz.1.symm ▸ hz,hz.1,by rw [← h₁,he T hb],fun r hr => ?_⟩
  obtain ⟨s,h,rfl⟩ := (show r ∈ φ '' Icc 0 T from hi.symm ▸ hr)
  refine ⟨s,h,he _ h,fun hu => ⟨(hm.lt_iff_lt ha h).mp ?_,(hm.lt_iff_lt h hb).mp ?_⟩⟩
  · rw [h₀]; exact hu.1
  · rw [h₁]; exact hu.2

namespace Design
variable (D : Design) {y : ℝ → ℝ}

def pace (σ : ℝ) (o : Bool) (e δ s h : ℝ) :=
  let t := time o δ s
  span δ/(turnSign o*(σ*D.X e t (branchU σ o (e*h)))*D.J t)

def track (σ : ℝ) (o : Bool) (e δ : ℝ) (y : ℝ → ℝ) (s : ℝ) :=
  D.place (time o δ s) (branchU σ o (e*y s))

theorem pace_pos (hη : 0 < D.η) (hσ : σ ∈ signs) (he : 0 < e) (hδ : Small δ)
    (hs : D.Safe σ o e δ s h) : 0 < D.pace σ o e δ s h :=
  div_pos hδ.span_pos (mul_pos (D.X_signed hσ he hs) (D.J_pos hη (time_inside hδ o s)))

theorem pace_rate (hη : 0 < D.η) (hσ : σ ∈ signs) (he : 0 < e) (hδ : Small δ)
    (hs : D.Safe σ o e δ s h) :
    D.pace σ o e δ s h*phaseD s * σ * D.J (time o δ s) =
      rate o δ s / D.X e (time o δ s) (branchU σ o (e*h)) := by
  have hj := (D.J_pos hη (time_inside hδ o s)).ne'
  have hx := right_ne_zero_of_mul (right_ne_zero_of_mul (D.X_signed hσ he hs).ne')
  simp only [pace,rate]
  have hn := sign_ne hσ
  cases o <;> simp only [turnSign,Bool.false_eq_true,ite_false,ite_true] <;> field_simp

theorem pace_cont (hη : 0 < D.η) (hσ : σ ∈ signs) (he : 0 < e) (hδ : Small δ)
    (hy : ContinuousOn y (Icc 0 1)) (hs : ∀ s ∈ Icc (0:ℝ) 1, D.Safe σ o e δ s (y s)) :
    ContinuousOn (fun s => D.pace σ o e δ s (y s)) (Icc 0 1) := by
  intro t ht
  have hu := (branchU_smooth (hs t ht).1).continuousAt.comp_continuousWithinAt
    (f := fun s => e*y s) (continuousWithinAt_const.mul (hy t ht))
  have hx := (D.X_cont e).continuousAt.comp_continuousWithinAt (x := t)
    (f := fun s => (time o δ s,branchU σ o (e*y s)))
    ((time_cont o δ).continuousWithinAt.prodMk hu)
  exact continuousWithinAt_const.div
    ((continuousWithinAt_const.mul (continuousWithinAt_const.mul hx)).mul
      (D.J_cont.comp (time_cont _ _)).continuousWithinAt)
    (mul_pos (D.X_signed hσ he (hs _ ht)) (D.J_pos hη (time_inside hδ o t))).ne'

theorem track_deriv (hη : 0 < D.η) (hσ : σ ∈ signs) (he : 0 < e) (hδ : Small δ)
    (hf : D.realizes e δ f g) (hy : Follows (D.motion σ o e δ) 0 1 a y)
    (h : s ∈ Icc (0:ℝ) 1) (hs : D.Safe σ o e δ s (y s)) :
    HasDerivWithinAt (D.track σ o e δ y)
      ((D.pace σ o e δ s (y s)*phaseD s) • σ • field f g (D.track σ o e δ y s)) (Icc 0 1) s := by
  apply D.velocity (a := time o δ) (b := fun t => branchU σ o (e*y t))
    (w := fun t => D.pace σ o e δ t (y t)*phaseD t) hη hf (time_inside hδ o s)
  · have hx := right_ne_zero_of_mul (right_ne_zero_of_mul (D.X_signed hσ he hs).ne')
    rw [D.pace_rate hη hσ he hδ hs,div_mul_cancel₀ _ hx]
    exact (time_deriv o δ s).hasDerivWithinAt
  · rw [D.pace_rate hη hσ he hδ hs,← D.motion_eq hη hσ he hδ hs]
    exact (branchU_deriv hσ hs.1).comp_hasDerivWithinAt s (h := fun t => e*y t)
      (((Scalar.on_segment zero_le_one hy).2 s h).const_mul e)

end Design
end
end SmalePugh.Proof.Compress
end

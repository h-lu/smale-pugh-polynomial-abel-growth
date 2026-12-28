module

public import SmalePugh.Proof.MotionLimit
public import SmalePugh.Proof.UniformTracking
import Mathlib.Tactic.Linarith

/-!
# Uniform tracking on a leg for every reference path in the stated band
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace SmalePugh.Proof.Compress
open Support Support.Flow Support.Lens Support.Compression Support.Planar
@[expose] public section

variable {σ b L ε a : ℝ} {o : Bool} {m n : ℕ} {p : Pair} {x : ℝ → ℝ}

def band (p : Pair) (σ b L : ℝ) (o : Bool) :=
  (Icc (0:ℝ) 1 ×ˢ Icc (-(L+b)) (L+b)) ∩
    {z : Plane | b/2 ≤ σ*(z.2-offset p o z.1)}

theorem band_compact (p : Pair) (σ b L : ℝ) (o : Bool) :
    IsCompact (band p σ b L o) :=
  (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le continuous_const (continuous_const.mul
      (continuous_snd.sub ((offset_cont _ _).comp continuous_fst))))

theorem band_inside {z : Plane} (hb : 0 < b) (hz : z ∈ band p σ b L o) :
    0 < σ*(z.2-offset p o z.1) := (half_pos hb).trans_le hz.2

theorem band_contains (hσ : σ ∈ signs) (hb : 0 < b)
    (hx : ∀ s ∈ Icc (0:ℝ) 1, |x s| ≤ L ∧ b ≤ σ*(x s-offset p o s)) :
    ∀ s ∈ Icc (0:ℝ) 1, ∀ u ∈ closedBall (x s) (b/2), (s,u) ∈ band p σ b L o := by
  intro s hs u hu
  obtain ⟨ht,hh⟩ := hx s hs
  have hd : |u-x s| ≤ b/2 := by simpa [mem_closedBall,Real.dist_eq] using hu
  have hd' : |σ*(u-x s)| ≤ b/2 := by rwa [abs_mul,sign_abs hσ,one_mul]
  refine ⟨⟨hs,?_⟩,?_⟩
  · exact ⟨by linarith [(abs_le.mp ht).1,(abs_le.mp hd).1],
      by linarith [(abs_le.mp ht).2,(abs_le.mp hd).2]⟩
  change b/2 ≤ σ*(u-offset p o s)
  linarith [(abs_le.mp hd').1]

theorem follows_reference (hx : Follows (active p) 0 1 a x) :
    Follows (reference p false) 0 1 a (x ∘ ideal false) := by
  have hs : MapsTo (ideal false) (Icc 0 1) (Icc 0 1) := fun _ _ => ideal_mem _ _
  obtain ⟨hc,hd⟩ := Scalar.on_segment zero_le_one hx
  unfold Follows
  rw [uIcc_of_le zero_le_one]
  refine ⟨by simp [ideal,hx.1],hc.comp (ideal_cont _).continuousOn hs,fun s h => ?_⟩
  have he := (hd _ (hs h)).comp s (ideal_deriv false s).hasDerivWithinAt hs
  simpa only [reference,turnSign,Bool.false_eq_true,ite_false,one_mul,
    Function.comp_apply,mul_comm] using! he

theorem constant_reference (p : Pair) (a : ℝ) :
    Follows (reference p true) 0 1 a (fun _ => a) :=
  ⟨rfl,continuousOn_const,fun _ _ => hasDerivWithinAt_const _ _ _⟩

namespace Family
variable (P : Family m n p) (τ : ℝ)

theorem uniform_limit (hσ : σ ∈ signs) (hb : 0 < b) (L : ℝ) (o : Bool)
    (hε : 0 < ε) :
    ∀ᶠ w in stages, ∀ z ∈ band p σ b L o,
      dist (P.model τ σ o w z.1 z.2) (reference p o z.1 z.2) < ε ∧
        P.safe τ σ o w z.1 z.2 := by
  apply filter_uniform (band_compact _ _ _ _ _)
  intro z hz
  have hp := band_inside hb hz
  obtain ⟨h₁,h₂⟩ := P.motion_limit τ hσ hp tendsto_fst
    (continuous_fst.continuousAt.tendsto.comp tendsto_snd)
    (continuous_snd.continuousAt.tendsto.comp tendsto_snd)
  have h₃ := (reference_smooth hp).continuousAt.tendsto.comp
    (tendsto_snd (f := stages) (g := 𝓝 z))
  exact ((h₂.dist h₃).eventually (gt_mem_nhds (by simpa [Function.uncurry]))).and h₁

theorem track (hσ : σ ∈ signs) (hb : 0 < b) (L : ℝ) (o : Bool)
    (hε : 0 < ε) :
    ∀ᶠ w in stages, ∀ a x, Follows (reference p o) 0 1 a x →
      (∀ s ∈ Icc (0:ℝ) 1, |x s| ≤ L ∧ b ≤ σ*(x s-offset p o s)) →
      ∃ y, Follows (P.model τ σ o w) 0 1 a y ∧ ∀ s ∈ Icc (0:ℝ) 1,
        dist (y s) (x s) < ε ∧ P.safe τ σ o w s (y s) := by
  have hc := band_compact p σ b L o
  have hf : Scalar.RegularOn (reference p o) (band p σ b L o) :=
    Scalar.regular_c1 hc fun _ hz => reference_smooth (band_inside hb hz)
  have hg : ∀ᶠ w in stages, Scalar.RegularOn (P.model τ σ o w) (band p σ b L o) := by
    filter_upwards [P.uniform_limit τ hσ hb L o one_pos,
      (limit_η (tendsto_id (x := stages))).eventually self_mem_nhdsWithin,
      (limit_δ (tendsto_id (x := stages))).eventually small_event] with w h hη hδ
    exact Scalar.regular_c1 hc fun z hz =>
      (P.design τ w.1).motion_smooth hη hδ (h z hz).2
  have ht := Scalar.track_family zero_le_one hc (half_pos hb) hf hg
    (fun _ => P.uniform_limit τ hσ hb L o) hε
  exact ht.mono fun _ h a x hx hs => h a x hx (band_contains hσ hb hs)

end Family
end
end SmalePugh.Proof.Compress
end

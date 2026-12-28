module

public import SmalePugh.Support.Flows
public import SmalePugh.Proof.Integral
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

/-!
# Oriented changes of time along actual finite flights

We extend the speed as a positive continuous function of time by
projection onto the flight interval. Only this scalar extension is used
when differentiating the inverse at the two endpoints.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof
open Support Support.Flow
public section

theorem inverse_derivative {f : ℝ → ℝ} (hm : StrictMono f) (hc : Continuous f)
    {t v : ℝ} (hd : HasDerivAt f v t) (hv : v ≠ 0) :
    HasDerivAt (Function.invFun f) v⁻¹ (f t) := by
  have hl := Function.leftInverse_invFun hm.injective
  have he : ∀ᶠ y in 𝓝 (f t), f (Function.invFun f y) = y := by
    have h : Icc (f (t-1)) (f (t+1)) ∈ 𝓝 (f t) := Icc_mem_nhds (hm (by linarith)) (hm (by linarith))
    filter_upwards [h] with y hy
    obtain ⟨x,_,hx⟩ := intermediate_value_Icc (by linarith) hc.continuousOn hy
    exact Function.invFun_eq ⟨x,hx⟩
  have hi : ContinuousAt (Function.invFun f) (f t) := by
    rw [ContinuousAt,hl t]
    apply tendsto_order.mpr
    constructor
    · intro a ha
      filter_upwards [he, Ioi_mem_nhds (hm ha)] with y hy h
      exact hm.lt_iff_lt.mp (hy.symm ▸ (show f a < y from h))
    · intro a ha
      filter_upwards [he, Iio_mem_nhds (hm ha)] with y hy h
      exact hm.lt_iff_lt.mp (hy.symm ▸ (show y < f a from h))
  apply HasDerivAt.of_local_left_inverse hi _ hv he
  rwa [hl t]

/-- The clock lemma with a general state space, prescribing the velocity
along the flight instead of imposing a sign condition outside it. -/
theorem reparametrize {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} (hT : 0 < T) {x : ℝ → E} {w : ℝ → ℝ} {F : E → E}
    (hw : ContinuousOn w (Icc 0 T)) (hp : ∀ t ∈ Icc 0 T, 0 < w t)
    (hx : ∀ t ∈ Icc 0 T, HasDerivWithinAt x (w t • F (x t)) (Icc 0 T) t) :
    ∃ (S : ℝ) (φ : ℝ → ℝ) (z : ℝ → E), 0 < S ∧ StrictMonoOn φ (Icc 0 T) ∧
      φ '' Icc 0 T = Icc 0 S ∧ φ 0 = 0 ∧ φ T = S ∧
      Follows (fun _ => F) 0 S (x 0) z ∧ ∀ t ∈ Icc 0 T,
      z (φ t) = x t ∧ HasDerivWithinAt φ (w t) (Icc 0 T) t := by
  let g : Arc 0 T ℝ := Arc.restrict ((uIcc_of_le hT.le).symm ▸ hw)
  let φ : ℝ → ℝ := fun u => ∫ s in (0 : ℝ)..u, Arc.out g s
  have hd (t : ℝ) : HasDerivAt φ (Arc.out g t) t := Arc.deriv_primitive g t
  have he (t : ℝ) (ht : t ∈ Icc 0 T) : Arc.out g t = w t := by
    rw [Arc.out_mem _ (show t ∈ uIcc 0 T by rwa [uIcc_of_le hT.le])]
    rfl
  have hm : StrictMono φ := by
    apply strictMono_of_deriv_pos
    intro t
    rw [(hd t).deriv]
    change 0 < w (projIcc _ _ inf_le_sup t)
    exact hp _ ((uIcc_of_le hT.le) ▸ (projIcc _ _ inf_le_sup t).2)
  have hc : Continuous φ := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hz : φ 0 = 0 := intervalIntegral.integral_same
  have hS : 0 < φ T := hz ▸ hm hT
  have him := ContinuousOn.image_Icc_of_monotoneOn hT.le hc.continuousOn
    (hm.monotone.monotoneOn _)
  rw [hz] at him
  let ψ := Function.invFun φ
  have hi : Function.LeftInverse ψ φ := Function.leftInverse_invFun hm.injective
  have hmap : MapsTo ψ (Icc 0 (φ T)) (Icc 0 T) := by
    rw [← him]
    rintro _ ⟨t,ht,rfl⟩
    rwa [hi t]
  have hz' (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt φ (w t) t := he t ht ▸ hd t
  refine ⟨φ T,φ,x ∘ ψ,hS,hm.strictMonoOn _,him,hz,rfl,?_,
    fun t ht => ⟨congrArg x (hi t),(hz' t ht).hasDerivWithinAt⟩⟩
  unfold Follows
  rw [uIcc_of_le hS.le]
  have hder : ∀ s ∈ Icc 0 (φ T),
      HasDerivWithinAt (x ∘ ψ) (F ((x ∘ ψ) s)) (Icc 0 (φ T)) s := by
    intro s hs
    rw [← him] at hs
    obtain ⟨t,ht,rfl⟩ := hs
    have hψ : HasDerivAt ψ (w t)⁻¹ (φ t) :=
      inverse_derivative hm hc (hz' t ht) (hp t ht).ne'
    have h := (hx _ (hmap (show φ t ∈ Icc 0 (φ T) by rw [← him]; exact mem_image_of_mem _ ht))).scomp
      _ hψ.hasDerivWithinAt hmap
    rw [hi t, smul_smul, inv_mul_cancel₀ (hp t ht).ne', one_smul] at h
    simpa only [Function.comp_apply,hi t] using h
  exact ⟨congrArg x (by rw [← hz, hi 0,hz]), fun _ h => (hder _ h).continuousWithinAt, hder⟩

theorem changeClock : ChangeClock := by
  intro f g σ T w x hσ hT hx hw hp
  refine reparametrize (w := fun t => σ*w (x t)) (F := fun u => σ • field f g u)
    hT (continuousOn_const.mul hw) hp ?_
  intro t ht
  have hd := hx.2.2 t (show t ∈ uIcc 0 T by rwa [uIcc_of_le hT.le])
  rw [uIcc_of_le hT.le] at hd
  rw [smul_smul, show σ * w (x t) * σ = w (x t) from by
    rcases hσ with h | h <;> change σ = _ at h <;> rw [h] <;> ring]
  exact hd

end
end SmalePugh.Proof
end

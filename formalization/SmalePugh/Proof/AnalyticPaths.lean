module

public import SmalePugh.Proof.WholeElementary
import Mathlib.Tactic.Linarith

/-!
# Analytic square root and reciprocal of a strictly positive path
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Kinetics
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Real

variable {a b : ℝ} {X : Arc a b ℝ} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → Arc a b ℝ} {x : E}

theorem unit_of_pos (h : ∀ t, 0 < X t) : IsUnit X := by
  refine isUnit_iff_exists_inv.mpr ⟨⟨_,X.continuous.inv₀ fun t => (h t).ne'⟩,?_⟩
  ext t
  exact mul_inv_cancel₀ (h t).ne'

theorem inv_apply (h : IsUnit X) (t : uIcc a b) : Ring.inverse X t = (X t)⁻¹ := by
  have ht : X t * Ring.inverse X t = 1 := DFunLike.congr_fun (Ring.mul_inverse_cancel X h) t
  exact eq_inv_of_mul_eq_one_left (mul_comm _ _ |>.trans ht)

theorem root_analytic (h : AnalyticAt ℝ f x) (hp : ∀ t, 0 < f x t) :
    AnalyticAt ℝ (fun z => Arc.root (f z)) x := by
  let V := Ring.inverse (f x)
  have hu := unit_of_pos hp
  have hc : AnalyticAt ℝ (fun z => f z*V) x := h.mul analyticAt_const
  have he : f x * V = 1 := Ring.mul_inverse_cancel _ hu
  have hh : AnalyticAt ℝ (fun z => Arc.root (f x) * Arc.root (f z*V)) x :=
    analyticAt_const.mul (Arc.root_comp hc.contDiffAt he).analyticAt
  apply hh.congr
  refine Eventually.of_forall fun z => ?_
  ext t
  simp only [ContinuousMap.mul_apply,Arc.root_apply,V,inv_apply hu]
  rw [← sqrt_mul (hp t).le,mul_left_comm,mul_inv_cancel₀ (hp t).ne',mul_one]

theorem inverse_analytic (h : AnalyticAt ℝ f x) (hp : ∀ t, 0 < f x t) :
    AnalyticAt ℝ (fun z => Ring.inverse (f z)) x :=
  (show AnalyticAt ℝ Ring.inverse (f x) from analyticAt_inverse (unit_of_pos hp).unit).comp h

omit [NormedSpace ℝ E] in
theorem inverse_near (h : ContinuousAt f x) (hp : ∀ t, 0 < f x t) :
    ∀ᶠ z in 𝓝 x, IsUnit (f z) :=
  h.eventually (Units.isOpen.eventually_mem (unit_of_pos hp))

end
end SmalePugh.Proof.Kinetics
end

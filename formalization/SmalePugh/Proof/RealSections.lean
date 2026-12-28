module

public import SmalePugh.Proof.ScaledControl
import Mathlib.Tactic.Linarith

/-!
# Unique analytic continuations of real simple roots
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Weight
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Cub Inverse Polynomial
open scoped ContDiff


variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    {g : P → ℝ → ℝ} {p : P} {r : ℝ}

omit [CompleteSpace P] in
theorem directional_deriv (h : AnalyticAt ℝ (Function.uncurry g) (p,r)) :
    deriv (g p) r = fderiv ℝ (Function.uncurry g) (p,r) (0,1) := by
  have he := (h.differentiableAt.hasFDerivAt.comp r (hasFDerivAt_prodMk_right p r))
  exact he.hasDerivAt.deriv

omit [CompleteSpace P] in
theorem simple_near (h : AnalyticAt ℝ (Function.uncurry g) (p,r))
    (hd : deriv (g p) r ≠ 0) :
    ∀ᶠ y in 𝓝 (p,r), g y.1 y.2 = 0 → analyticOrderAt (g y.1) y.2 = 1 := by
  have hc : ContinuousAt (fun y => fderiv ℝ (Function.uncurry g) y (0,1)) (p,r) :=
    h.fderiv.continuousAt.clm_apply continuousAt_const
  rw [directional_deriv h] at hd
  filter_upwards [hc.eventually_ne hd,h.eventually_analyticAt] with ⟨q,t⟩ hn ha hz
  have ht : AnalyticAt ℝ (g q) t := ha.curry_right
  apply ht.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hz
  rw [directional_deriv ha]
  exact hn

theorem one_section (h : AnalyticAt ℝ (Function.uncurry g) (p,r))
    (hz : g p r = 0) (hd : deriv (g p) r ≠ 0) :
    ∃ w : P → ℝ, ContinuousAt w p ∧ w p = r ∧
      (∀ᶠ y in 𝓝 (p,r), g y.1 y.2 = 0 ↔ w y.1 = y.2) ∧
      ∀ᶠ q in 𝓝 p, g q (w q) = 0 ∧ analyticOrderAt (g q) (w q) = 1 := by
  have hi := scalar_regular h.curry_right.differentiableAt.hasDerivAt hd
  let F := Function.uncurry g
  have ha : ContDiffAt ℝ ω F (p,r) := h.contDiffAt
  have hinv : (fderiv ℝ F (p,r) ∘L ContinuousLinearMap.inr ℝ P ℝ).IsInvertible := by
    have he := (h.differentiableAt.hasFDerivAt.comp r (hasFDerivAt_prodMk_right p r)).fderiv
    change fderiv ℝ (g p) r = _ at he
    rw [show fderiv ℝ F (p,r) ∘L ContinuousLinearMap.inr ℝ P ℝ = fderiv ℝ (g p) r from he.symm]
    exact ⟨ContinuousLinearEquiv.ofBijective _
      (LinearMap.ker_eq_bot.mpr hi.1) (LinearMap.range_eq_top.mpr hi.2),rfl⟩
  have hn : (ω : ℕ∞ω) ≠ 0 := by decide
  let w := ha.implicitFunction hn hinv
  have hw : ContinuousAt w p := (ha.contDiffAt_implicitFunction hn hinv).continuousAt
  have hw' : w p = r := ha.implicitFunction_apply_self hn hinv
  have he : ∀ᶠ y in 𝓝 (p,r), g y.1 y.2 = 0 ↔ w y.1 = y.2 := by
    rw [← hz]
    exact ha.eventually_apply_eq_iff_implicitFunction hn hinv
  refine ⟨w,hw,hw',he,?_⟩
  have ht : Tendsto (fun q => (q,w q)) (𝓝 p) (𝓝 (p,r)) := by
    rw [← hw']
    exact tendsto_id.prodMk_nhds hw.tendsto
  filter_upwards [ht.eventually he,ht.eventually (simple_near h hd)] with q hq hs
  exact ⟨hq.mpr rfl,hs (hq.mpr rfl)⟩

end
end SmalePugh.Proof.Weight
end

module

public import SmalePugh.Proof.PolynomialOrders
import Mathlib.Tactic.Linarith

/-!
# The eighth-order obstruction and upper semicontinuity for moving roots
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Weight
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Cub Inverse Polynomial
open scoped ContDiff


theorem relation_power {r : ℝ} (hr : Relation ((X-C r)^8)) : r = 0 := by
  rw [Relation,sub_eq_add_neg,← map_neg,coeff_X_add_C_pow,coeff_X_add_C_pow,coeff_X_add_C_pow] at hr
  norm_num [Nat.choose] at hr
  apply eq_zero_of_pow_eq_zero (n := 3)
  linarith

theorem eighth {q σ r : ℝ} {v : Weights} (hq : q ≠ 0) (hσ : σ ∈ signs)
    (ho : 8 ≤ analyticOrderAt (evalC (phi q σ v)) r) : r = 0 ∧ v = 0 := by
  rw [phi_order hq hσ] at ho
  obtain ⟨hd,hm,hr⟩ := octic_shape hq hσ v
  have he := full_power hd hm ho
  rw [he] at hr
  have h := relation_power hr
  refine ⟨h,?_⟩
  have h0 : read q σ v = 0 := by
    rw [read,he,h,map_zero,sub_zero]
    funext i
    fin_cases i <;> norm_num [independent,coeff_X_pow]
  rw [← unscale_read hq hσ v,h0]
  funext i
  fin_cases i <;> simp [unscale]

theorem order_limit {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f : P → ℂ → ℂ} {x : P} {z : ℂ} {j : ℕ} {u : ℕ → P} {r : ℕ → ℂ}
    (hf : HolomorphicFamily f x z) (hu : Tendsto u atTop (𝓝 x))
    (hr : Tendsto r atTop (𝓝 z))
    (ho : ∀ᶠ n in atTop, j ≤ analyticOrderAt (f (u n)) (r n)) :
    j ≤ analyticOrderAt (f x) z := by
  have ht := hu.prodMk_nhds hr
  rw [order_iff hf.slice]
  intro k hk
  rw [tay_zero_iff]
  apply tendsto_nhds_unique_of_eventuallyEq (((hf.iterated k).joint.continuousAt.tendsto.comp ht))
    tendsto_const_nhds
  filter_upwards [ht.eventually hf.2,ho] with n ha hn
  exact tay_zero_iff.mp ((order_iff (f := f (u n)) (z := r n) ha).mp hn k hk)

end
end SmalePugh.Proof.Weight
end

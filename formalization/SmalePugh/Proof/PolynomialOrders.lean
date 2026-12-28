module

public import SmalePugh.Proof.Triangular
public import SmalePugh.Proof.Dilate
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Taylor coefficients of a complexified polynomial at real points
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Weight
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Cub Inverse Polynomial
open scoped ContDiff


theorem evalC_apply (p : Polynomial ℝ) (z : ℂ) : evalC p z = aeval z p := rfl

theorem evalC_real (p : Polynomial ℝ) (r : ℝ) : evalC p r = ((p.eval r : ℝ):ℂ) :=
  eval₂_hom (algebraMap ℝ ℂ) r

theorem evalC_analytic (p : Polynomial ℝ) (z : ℂ) : AnalyticAt ℂ (evalC p) z :=
  (show Differentiable ℂ (evalC p) from fun w =>
    (Polynomial.hasDerivAt_aeval p w).differentiableAt).analyticAt z

theorem evalC_iterated (p : Polynomial ℝ) (j : ℕ) :
    iteratedDeriv j (evalC p) = evalC (derivative^[j] p) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ,ih,Function.iterate_succ_apply']
    funext z
    exact Polynomial.deriv_aeval _

theorem tay_evalC (p : Polynomial ℝ) (r : ℝ) (j : ℕ) :
    tay (evalC p) r j = ((taylor r p).coeff j:ℂ) := by
  rw [tay,evalC_iterated,evalC_real,taylor_coeff,← factorial_smul_hasseDeriv,
    LinearMap.smul_apply,nsmul_eq_mul,eval_mul,eval_natCast]
  push_cast
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))

theorem poly_order {p : Polynomial ℝ} {r : ℝ} {j : ℕ} :
    j ≤ analyticOrderAt (evalC p) r ↔ ∀ k < j, (taylor r p).coeff k = 0 := by
  simp only [order_iff (evalC_analytic _ _),tay_evalC,Complex.ofReal_eq_zero]

theorem poly_order_eq {p : Polynomial ℝ} {r : ℝ} {j : ℕ} :
    analyticOrderAt (evalC p) r = j ↔
      (∀ k < j, (taylor r p).coeff k = 0) ∧ (taylor r p).coeff j ≠ 0 := by
  simp only [order_eq_iff (evalC_analytic _ _),tay_evalC,ne_eq,Complex.ofReal_eq_zero]

theorem phi_order {q σ : ℝ} (hq : q ≠ 0) (hσ : σ ∈ signs) (v : Weights) (z : ℂ) :
    analyticOrderAt (evalC (phi q σ v)) z = analyticOrderAt (evalC (monic q σ v)) z := by
  have he : evalC (phi q σ v) = fun z => (lead q σ:ℂ)*evalC (monic q σ v) z := by
    rw [phi_eq hq hσ]; funext w; simp [evalC,eval₂_mul]
  rw [he]
  exact constant_factor (Complex.ofReal_ne_zero.mpr (lead_ne hq hσ)) (evalC_analytic _ _)

theorem full_power {p : Polynomial ℝ} {r : ℝ} (hd : p.natDegree = 8) (hm : p.Monic)
    (ho : 8 ≤ analyticOrderAt (evalC p) r) : p = (X-C r)^8 := by
  have hz := (poly_order (j := 8) (p := p) (r := r)).mp ho
  have ht : taylor r p = X^8 := by
    ext n
    rw [coeff_X_pow]
    rcases lt_trichotomy n 8 with hn|rfl|hn
    · rw [ite_eq_right hn.ne,hz _ hn]
    · rw [ite_eq_left rfl,← hd,coeff_taylor_natDegree]; exact hm
    rw [ite_eq_right hn.ne',coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_taylor,hd])]
  have ht' := congrArg (taylor (-r)) ht
  rw [taylor_taylor,neg_add_cancel,taylor_zero,taylor_apply,pow_comp,X_comp,map_neg,← sub_eq_add_neg] at ht'
  exact ht'

end
end SmalePugh.Proof.Weight
end

module

public import SmalePugh.Proof.ScaledOrders
import Mathlib.Tactic.Linarith

/-!
# Real Taylor coefficients after analytic division and state scaling
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Weight
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Cub Inverse Polynomial
open scoped ContDiff


open scoped ComplexConjugate

theorem I_real (p : Pair) (r : ℝ) : conj (I p r) = I p r := by
  have he : conj (J p 1 r) = J p 1 r := by
    by_cases h : (backward p 1 r).Nonempty
    · have h₁ := solves_conj (show Solves p 1 (-1) (r:ℂ) h.choose from h.choose_spec)
      rw [Complex.conj_ofReal] at h₁
      conv_lhs => rw [J,dite_eq_left h]
      exact left_value h₁
    simp [J,h]
  unfold I; split <;> norm_num [he,map_ofNat]

theorem tay_real {g : ℂ → ℂ} {r : ℝ} (hg : AnalyticAt ℂ g r)
    (hc : ∀ᶠ x : ℝ in 𝓝 r, conj (g x) = g x) (j : ℕ) :
    ((tay g r j).re:ℂ) = tay g r j := by
  have he (k : ℕ) :
      ∀ᶠ x : ℝ in 𝓝 r, conj (iteratedDeriv k g x) = iteratedDeriv k g x := by
    induction k with
    | zero => simpa using hc
    | succ k ih =>
      filter_upwards [ih.eventually_nhds,
        (Complex.continuous_ofReal.tendsto r).eventually hg.eventually_analyticAt] with x hx ha
      have han (i : ℕ) : AnalyticAt ℂ (iteratedDeriv i g) x := by
        induction i with
        | zero => simpa using ha
        | succ i hi => rw [iteratedDeriv_succ]; exact hi.deriv
      have hd := (han k).differentiableAt.hasDerivAt.comp_ofReal
      have hi := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x hd
      rw [iteratedDeriv_succ]
      exact hi.unique (hd.congr_of_eventuallyEq hx)
  rw [← Complex.conj_eq_iff_re,tay,map_div₀,(he j).self_of_nhds,map_natCast]

theorem expand_reality {q σ : ℝ} {f : Triple → ℝ} (hq : q ≠ 0) (hf : LocalInverse q σ f)
    (v : Weights) (r : ℝ) :
    ∀ᶠ y in 𝓝 (((q,0,v),r) : Parameters × ℝ),
      y.1.2.1 ≠ 0 → y.1.2.2 3 ≠ 0 →
        conj (expand f y.1 y.2) = expand f y.1 y.2 := by
  have ht : Continuous (fun y : Parameters × ℝ => (y.1,(y.2:ℂ))) := by fun_prop
  filter_upwards [(ht.tendsto ((q,0,v),r)).eventually (expand_spec hq hf v r)]
    with ⟨⟨u,d,w⟩,s⟩ hy hd hw
  have hn : d^5*w 3*d^8 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ hd) hw) (pow_ne_zero _ hd)
  have he := hy.2
  dsimp only at he
  rw [← Complex.ofReal_mul] at he
  have h := I_real (coords f (u,d,w)).pair (d*s)
  rw [he,map_mul,Complex.conj_ofReal] at h
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hn) h

theorem expand_real_tay {q σ : ℝ} {f : Triple → ℝ} (hq : q ≠ 0) (hf : LocalInverse q σ f)
    (v : Weights) (r : ℝ) :
    ∀ᶠ y in 𝓝 ((q,0,v) : Parameters), y.2.1 ≠ 0 → y.2.2 3 ≠ 0 → ∀ j,
      ((tay (expand f y) r j).re:ℂ) = tay (expand f y) r j := by
  have ht : Tendsto (fun y : Parameters => (y,r)) (𝓝 (q,0,v)) (𝓝 ((q,0,v),r)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [ht.eventually (expand_reality hq hf v r).eventually_nhds,
    (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually (expand_family hq hf v r).2]
    with y hy ha hd hw j
  refine tay_real (g := expand f y) ha ?_ j
  filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hy] with x hx
  exact hx hd hw

end
end SmalePugh.Proof.Weight
end

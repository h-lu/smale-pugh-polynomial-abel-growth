module

public import SmalePugh.Proof.Flow
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Exact analytic orders of the return and divided displacement

The common square has order two at the origin only. Derivatives below
refer to the actual endpoint function on its open domain.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof
public section

variable {K : Type} [RCLike K] {r : K} {p : Pair} {a : ℝ}

theorem displacement_factor (p : Pair) (a : ℝ) (r : K) :
    displacement p a r = r ^ 2 * deflated p a r := by
  by_cases h : r = 0
  · subst r
    simp [displacement]
  · rw [deflated, ite_eq_right h, mul_div_cancel₀ _ (pow_ne_zero 2 h)]

theorem displacement_order (hr : r ∈ domain p a) :
    analyticOrderAt (displacement p a) r =
        (open Classical in if r = 0 then 2 else 0) + analyticOrderAt (deflated p a) r := by
  have he : (displacement p a : K → K) = id ^ 2 * deflated p a :=
    funext (displacement_factor p a)
  have hi : AnalyticAt K id r := analyticAt_id
  rw [he, analyticOrderAt_mul (hi.pow 2) (analytic_deflated hr), analyticOrderAt_pow hi]
  split
  · subst r
    simp
  · rename_i hn
    rw [hi.analyticOrderAt_eq_zero.mpr hn]
    simp

theorem ret_eq_linear_quadratic (p : Pair) (a : ℝ) :
    (ret p a : K → K) = fun s => s + s^2 * deflated p a s := by
  funext s
  rw [← displacement_factor, displacement, add_sub_cancel]

theorem ret_deriv_eq (hr : r ∈ domain p a) :
    deriv (ret p a) r = 1 + (2*r * deflated p a r + r^2 * deriv (deflated p a) r) := by
  have hd := (analytic_deflated hr).differentiableAt.hasDerivAt
  rw [ret_eq_linear_quadratic]
  simpa using ((hasDerivAt_id' r).fun_add (((hasDerivAt_id' r).pow 2).fun_mul hd)).deriv

theorem ret_second (p : Pair) (a : ℝ) :
    iteratedDeriv 2 (ret p a) (0 : K) = 2 * deflated p a (0 : K) := by
  have hd := analytic_deflated (zero_mem (K := K) p a)
  have hi := hasDerivAt_id' (0 : K)
  have he : deriv (ret p a) =ᶠ[𝓝 (0 : K)] fun s =>
      1 + (2*s * deflated p a s + s^2 * deriv (deflated p a) s) :=
    ((return_open p a).eventually_mem (zero_mem p a)).mono fun _ hs => ret_deriv_eq hs
  rw [show 2 = 1+1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, he.deriv_eq]
  have h₁ := (hi.const_mul 2).fun_mul hd.differentiableAt.hasDerivAt
  have h₂ := (hi.pow 2).fun_mul hd.deriv.differentiableAt.hasDerivAt
  simpa using ((h₁.add h₂).const_add 1).deriv

theorem deflation : Support.Deflation :=
  fun _ _ p a _ => ⟨ret_second p a, fun _ hr =>
    ⟨displacement_factor _ _ _,displacement_order hr⟩⟩

theorem analytic_simple {f : K → K} (h : AnalyticAt K f r) :
    analyticOrderAt f r = 1 ↔ f r = 0 ∧ deriv f r ≠ 0 := by
  simpa using analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (n := 1) h

theorem closed_deflated {s : ℝ} (hs : s ≠ 0) :
    s ∈ closed p a ↔ s ∈ domain p a ∧ deflated p a s = 0 := by
  have he := displacement_factor p a s
  unfold displacement at he
  rw [closed, mem_ofPred_eq, ← sub_eq_zero, he, mul_eq_zero, or_iff_right (pow_ne_zero 2 hs)]

theorem hyperbolic_iff_order {s : ℝ} (hs : s ≠ 0) :
    Hyperbolic p a s ↔ s ∈ domain p a ∧ analyticOrderAt (deflated p a) s = 1 := by
  have h (hd : s ∈ domain p a) :
      analyticOrderAt (deflated p a) s = 1 ↔ ret p a s = s ∧ deriv (ret p a) s ≠ 1 := by
    have he := displacement_order hd
    rw [ite_eq_right hs, zero_add] at he
    have ha : AnalyticAt ℝ (displacement p a) s := (analytic_ret hd).sub analyticAt_id
    have h' := ((analytic_ret hd).differentiableAt.hasDerivAt.sub (hasDerivAt_id' s)).deriv
    change deriv (displacement p a) s = deriv (ret p a) s - 1 at h'
    rw [← he, analytic_simple ha, h', displacement, sub_eq_zero, sub_ne_zero]
  constructor
  · rintro ⟨⟨hd,hr⟩,v,hv,hv'⟩
    exact ⟨hd,(h hd).mpr ⟨hr, hv'.deriv.symm ▸ hv⟩⟩
  · rintro ⟨hd,ho⟩
    obtain ⟨hr,hv⟩ := (h hd).mp ho
    exact ⟨⟨hd,hr⟩,_,hv,(analytic_ret hd).differentiableAt.hasDerivAt⟩

theorem simpleReturn : Support.SimpleReturn :=
  fun _ _ _ _ hr => ⟨closed_deflated hr, hyperbolic_iff_order hr⟩

end
end SmalePugh.Proof
end

module

public import SmalePugh.Proof.PullTime
public import SmalePugh.Proof.CoefficientSize
import Mathlib.Tactic.Linarith

/-!
# State dilation over the real and complex scalars
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section


variable {K : Type} [RCLike K] {p : Pair} {s a b : ℝ} {r : K} {x : ℝ → K}

theorem degree_rescale (hs : s ≠ 0) (p : Pair) (d : ℕ) :
    DegreeLE (rescale s p) d ↔ DegreeLE p d := by
  simp only [DegreeLE,rescale,Polynomial.natDegree_C_mul (one_div_ne_zero (pow_ne_zero 2 hs)),
    Polynomial.natDegree_C_mul (one_div_ne_zero hs)]

theorem inv_rescale (hs : s ≠ 0) (p : Pair) : rescale s⁻¹ (rescale s p) = p := by
  simp only [rescale,one_div,inv_pow,inv_inv,← mul_assoc,← Polynomial.C_mul,
    mul_inv_cancel₀ hs,mul_inv_cancel₀ (pow_ne_zero 2 hs),map_one,one_mul,Prod.mk.eta]

theorem rescale_velocity (p : Pair) (hs : s ≠ 0) (t : ℝ) (r : K) :
    velocity (rescale s p) t (algebraMap ℝ K s * r) =
      algebraMap ℝ K s * velocity p t r := by
  have hn : algebraMap ℝ K s ≠ 0 := (map_ne_zero _).mpr hs
  simp only [velocity,rescale,Polynomial.eval_mul,Polynomial.eval_C,map_mul,map_div₀,map_one,map_pow]
  field_simp

theorem solves_rescale (hs : s ≠ 0) (h : Solves p a b r x) :
    Solves (rescale s p) a b (algebraMap ℝ K s * r) (fun t => algebraMap ℝ K s * x t) := by
  refine ⟨by simp [h.1],continuousOn_const.mul h.2.1,fun t ht => ?_⟩
  rw [rescale_velocity _ hs]
  exact (h.2.2 t ht).const_mul _

theorem rescale_domain (hs : s ≠ 0) :
    algebraMap ℝ K s * r ∈ domain (rescale s p) a ↔ r ∈ domain p a := by
  refine ⟨fun h => ?_,fun h => ⟨_,solves_rescale hs (path_solves h)⟩⟩
  have he := solves_rescale (inv_ne_zero hs) (path_solves h)
  have hn : algebraMap ℝ K s ≠ 0 := (map_ne_zero _).mpr hs
  rw [inv_rescale hs,map_inv₀,inv_mul_cancel_left₀ hn] at he
  exact ⟨_,he⟩

theorem rescale_ret (hs : s ≠ 0) (hr : r ∈ domain p a) :
    ret (rescale s p) a (algebraMap ℝ K s * r) = algebraMap ℝ K s * ret p a r :=
  (eq_return (solves_rescale hs (path_solves hr))).symm

theorem rescale_deflated (hs : s ≠ 0) (hr : r ∈ domain p a) :
    deflated (rescale s p) a (algebraMap ℝ K s * r) = deflated p a r / algebraMap ℝ K s := by
  have hn : algebraMap ℝ K s ≠ 0 := (map_ne_zero _).mpr hs
  by_cases hz : r = 0
  · subst r
    simp only [mul_zero,deflated,ite_true,rescale,Polynomial.eval_mul,Polynomial.eval_C,
      intervalIntegral.integral_const_mul,map_mul,map_div₀,map_one]
    ring
  rw [deflated,ite_eq_right (mul_ne_zero hn hz),deflated,ite_eq_right hz,displacement,
    rescale_ret hs hr,displacement]
  field_simp

theorem order_mul_arg {f : K → K} {c : K} (hc : c ≠ 0) (r : K) :
    analyticOrderAt (fun x => f (c*x)) r = analyticOrderAt f (c*r) := by
  have ha : AnalyticAt K (fun x => c*x) r := analyticAt_const.mul analyticAt_id
  apply analyticOrderAt_comp_of_deriv_ne_zero (f := f) ha
  simpa [((hasDerivAt_id' r).const_mul c).deriv] using hc

theorem rescale_order (hs : s ≠ 0) (hr : r ∈ domain p a) :
    analyticOrderAt (deflated (rescale s p) a) (algebraMap ℝ K s * r) =
      analyticOrderAt (deflated p a) r := by
  have hn : algebraMap ℝ K s ≠ 0 := (map_ne_zero _).mpr hs
  rw [← order_mul_arg hn r]
  refine (analyticOrderAt_congr ?_).trans
    (constant_factor (inv_ne_zero hn) (analytic_deflated hr))
  filter_upwards [(return_open p a).eventually_mem hr] with x hx
  rw [rescale_deflated hs hx,inv_mul_eq_div]

end
end SmalePugh.Proof
end

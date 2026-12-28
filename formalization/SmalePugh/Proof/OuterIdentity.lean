module

public import SmalePugh.Proof.UniformSubstitution
import Mathlib.Tactic.Linarith

/-!
# The residual integral after subtracting the proportional part
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Cub
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Polynomial

def ratio (x : Chart) := x 0/x 1

theorem residual_eq (x : Chart) (hx : x.valid) (hn : x 1 ≠ 0) :
    x.data.2 - C (ratio x)*x.data.1 =
      C (x 8-ratio x*x 7) - C ((x 1)⁻¹)*(C (x 6)*U.derivative + C x.beta*L.derivative) := by
  rw [← adapt_eq x hx hn]
  simp only [Adapt.pair,Adapt.P,fromPQ,derivative_add,derivative_C_mul,ratio]
  simp [adapt,map_sub,map_mul,div_eq_mul_inv]
  ring

def residual (x : Chart) : Col :=
  ![x 8 / x.delta - ratio x*(x 7/x.delta), -(x 1)⁻¹*(x 6/x.delta),
    -(x 1)⁻¹*(x.beta/x.delta), ratio x]

theorem residual_formula (x : Chart) (hx : x.valid) (hn : x 1 ≠ 0) (y t : ℝ) :
    errorLaw (residual x) t y =
      (x.delta)⁻¹*((x.data.2.eval t-ratio x*x.data.1.eval t)*y/(1+ratio x*y)) := by
  have h := congrArg (Polynomial.eval t) (residual_eq x hx hn)
  simp only [eval_sub,eval_mul,eval_add,eval_C] at h
  rw [h]
  simp [errorLaw,residual,div_eq_mul_inv]
  ring

theorem residual_integral (x : Chart) (hx : x.valid) (hn : x 1 ≠ 0) (r : ℝ)
    (hr : r ∈ closed x.data (-1)) (hr' : r ≠ 0)
    (hu : ∀ t ∈ segment, 1+ratio x*reciprocal x.data r t ≠ 0) :
    (∫ t in (-1:ℝ)..1, errorLaw (residual x) t (reciprocal x.data r t)) = -2*(x 7/x.delta) := by
  have hi := integrated _ _ _ hr hr' (segment_eq ▸ hu)
  have ha := (chart_means x).1
  unfold mean at ha
  simp_rw [residual_formula x hx hn]
  rw [intervalIntegral.integral_const_mul]
  rw [← ha]
  linear_combination x.delta⁻¹ * hi

theorem extreme_n {x : Chart} (hx : x.valid) (he : x.extreme) : x 1^2 = 1 := by
  simpa only [he.1,zero_pow two_ne_zero,zero_add] using hx.1

theorem ratio_limit {u : ℕ → Chart} {x : Chart} (he : ExtremalLimit u x) :
    Tendsto (fun i => ratio (u i)) atTop (𝓝 0) := by
  have hn : x 1 ≠ 0 := by
    intro hn
    have h := extreme_n he.2.1 he.2.2.1
    rw [hn] at h; norm_num at h
  simpa only [ratio,he.2.2.1.1,zero_div] using!
    (tendsto_pi_nhds.mp he.1 0).div (tendsto_pi_nhds.mp he.1 1) hn

theorem residual_limit {u : ℕ → Chart} {x : Chart} (he : ExtremalLimit u x) :
    ∃ c : ℝ, c ≠ 0 ∧ Tendsto (residual ∘ u) atTop (𝓝 ![0,0,c,0]) := by
  have hr := ratio_limit he
  obtain ⟨ht,hx,hE,_,_,_,_,hv,c,hc,hb⟩ := he
  have hn : x 1 ≠ 0 := by
    intro hn
    have h := extreme_n hx hE
    rw [hn] at h; norm_num at h
  have hi := ((tendsto_pi_nhds.mp ht 1).inv₀ hn).neg
  refine ⟨-(x 1)⁻¹*c,mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hn)) hc,?_⟩
  rw [tendsto_pi_nhds]
  intro i
  fin_cases i
  · simpa only [zero_mul,sub_zero] using! (hv 8 (by simp)).sub (hr.mul (hv 7 (by simp)))
  · simpa only [mul_zero] using! hi.mul (hv 6 (by simp))
  · exact hi.mul hb
  · exact hr

end
end SmalePugh.Proof.Cub
end

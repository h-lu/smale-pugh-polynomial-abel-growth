module

public import SmalePugh.Proof.OuterIdentity
import Mathlib.Tactic.Linarith

/-!
# Both limiting quartics and their reflected radical obstruction
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Cub
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Polynomial

theorem reflect_intL (f : ℝ → ℝ) : intL (fun t => f (-t)) = -intL f := by
  have h : (∫ t in (-1:ℝ)..1, L.derivative.eval (-t)*f (-t)) = intL f := by
    simpa only [neg_neg,intL] using intervalIntegral.integral_comp_neg
      (fun t => L.derivative.eval t*f t) (a := (-1:ℝ)) (b := 1)
  rw [← h,← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [deriv_L]
  ring

theorem extreme_data {x : Chart} (he : x.extreme) (hα : x 6 = 0) (ha : x 7 = 0)
    (hb : x 8 = 0) : x.data = (x.Q.derivative,0) := by
  simp [Chart.data,fromPQ,ha,hb,Chart.P,he.1,he.2.1,hα]

theorem extreme_radical {x : Chart} (hx : x.valid) (he : x.extreme) (hα : x 6 = 0)
    {z : ℝ} (hz : ∀ t ∈ Icc (-1:ℝ) 1, 0 ≤ z-2*x.Q.eval t) :
    intL (fun t => Real.sqrt (z-2*x.Q.eval t)) ≠ 0 := by
  have hn : x 1 ≠ 0 := by
    have h := extreme_n hx he
    intro h₀; rw [h₀] at h; norm_num at h
  have hl := he.2.2.2.2
  have hs : x 2 = 7*x 3 ∨ x 2 = -(7*x 3) :=
    sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith [he.2.2.2.1] : x 2^2 = (7*x 3)^2)
  rcases hs with h|h
  · have hq (t : ℝ) : z-2*x.Q.eval t = z+x 1*x 2/2*W.eval t := by
      simp [Chart.Q,Chart.R,hα,he.2.2.1,h,W_formula,Qstar]
      ring
    simp only [hq] at hz ⊢
    exact Radical.radicalNonvanishing _ _ (by positivity) hz
  have hq (t : ℝ) : z-2*x.Q.eval (-t) = z+(-x 1*x 2/2)*W.eval t := by
    simp [Chart.Q,Chart.R,hα,he.2.2.1,h,W_formula,Qstar,eval_M,eval_V]
    ring
  have hr : ∀ t ∈ Icc (-1:ℝ) 1, 0 ≤ z+(-x 1*x 2/2)*W.eval t := by
    intro t ht
    rw [← hq]
    exact hz _ ⟨by linarith [ht.2],by linarith [ht.1]⟩
  intro h₀
  have hp := reflect_intL (fun t => Real.sqrt (z-2*x.Q.eval t))
  simp only [hq,h₀,neg_zero] at hp
  exact Radical.radicalNonvanishing _ _ (div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hn) hl.ne') (by norm_num)) hr hp

theorem extreme_degree (x : Chart) : x.Q.natDegree ≤ 4 := by
  have hd := (chart_degree x).1
  have ht : x.Q.derivative.natDegree ≤ 3 := by
    rw [Chart.data,fromPQ] at hd
    simpa using (Polynomial.natDegree_sub_le_of_le hd
      (by simp : (C (x 7)).natDegree ≤ 3))
  rw [natDegree_derivative] at ht
  omega

end
end SmalePugh.Proof.Cub
end

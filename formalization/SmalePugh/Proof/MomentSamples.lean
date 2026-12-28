module

public import SmalePugh.Proof.RadicalRemainder
public import SmalePugh.Proof.SymmetricIntegral
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.Linarith

/-!
# Integrating the truncation and controlling the difference from the analytic radical
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Sample
open SmalePugh.Support
@[expose] public section

open Polynomial Moments


def node (i : ℕ) : ℝ := (2*i+1)/2^128

theorem node_pos (i : ℕ) : 0 < node i := by unfold node; positivity

theorem node_strict : StrictMono node := by
  intro i j h
  unfold node
  exact div_lt_div_of_pos_right (by gcongr) (by norm_num)

theorem small_argument {i : ℕ} (hi : i ≤ 22) {x : ℝ} (hx : |x| ≤ 2^20) :
    |node i * x| ≤ 1/2^100 := by
  rw [abs_mul,abs_of_pos (node_pos _)]
  exact (mul_le_mul (node_strict.monotone hi) hx (abs_nonneg x) (node_pos _).le).trans
    (by norm_num [node])

def trunc (q : Pair) (u : ℝ) : ℝ :=
  ∫ t in (-1:ℝ)..1, q.2.eval t * approx (u*q.1.eval t)

theorem trunc_eq (q : Pair) (u : ℝ) :
    trunc q u = ∑ j ∈ Finset.range terms.length,
      ((entry terms j:ℝ)*u^j/2^32) * moment (-1) q j := by
  let f := fun j (t : ℝ) => ((entry terms j:ℝ)*u^j/2^32)*(q.2.eval t * q.1.eval t ^ j)
  have hf (t : ℝ) : q.2.eval t * approx (u*q.1.eval t) =
      ∑ j ∈ Finset.range terms.length, f j t := by
    rw [approx,form_sum,Finset.sum_div,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    unfold f; rw [mul_pow]; ring
  have hc (j : ℕ) : Continuous (f j) :=
    continuous_const.mul (q.2.continuous.mul (q.1.continuous.pow _))
  simp only [trunc,hf]
  rw [intervalIntegral.integral_finsetSum (f := f) (fun j _ => (hc j).intervalIntegrable _ _)]
  simp only [f,intervalIntegral.integral_const_mul,moment]

set_option exponentiation.threshold 3600 in
theorem trunc_error {q : Pair} {i : ℕ} (hi : i ≤ 22)
    (hp : ∀ t ∈ Icc (-1:ℝ) 1, |q.1.eval t| ≤ 2^20)
    (hb : ∀ t ∈ Icc (-1:ℝ) 1, |q.2.eval t| ≤ 2^24) :
    |trunc q (node i) - radical (-1) q (node i)| ≤ 1/2^2900 := by
  let f := fun t => q.2.eval t * approx (node i*q.1.eval t)
  let g := fun t => q.2.eval t * Real.sqrt (1-2*node i*q.1.eval t)
  have hf : Continuous f := q.2.continuous.mul
    (((form terms).continuous.comp (continuous_const.mul q.1.continuous)).div_const _)
  have hg : Continuous g := q.2.continuous.mul
    (continuous_const.sub (continuous_const.mul q.1.continuous)).sqrt
  change |(∫ t in (-1:ℝ)..1, f t) - ∫ t in (-1:ℝ)..1, g t| ≤ _
  rw [← intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
    ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := 2^24 * (1/2^3000)) ?_).trans (by norm_num)
  intro t ht
  have ht' : t ∈ Icc (-1:ℝ) 1 := by
    rw [uIoc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at ht
    exact Ioc_subset_Icc_self ht
  unfold f g
  rw [Real.norm_eq_abs,← mul_sub,abs_mul,mul_assoc 2]
  exact mul_le_mul (hb t ht') (approx_error (small_argument hi (hp t ht'))) (abs_nonneg _)
    (by norm_num)

def pairAt (P b : List ℤ) (D : ℤ) : Pair :=
  (C (D:ℝ)⁻¹ * form P,C (D:ℝ)⁻¹ * form b)

theorem pair_moment (P b : List ℤ) (D : ℤ) (j : ℕ) :
    moment (-1) (pairAt P b D) j = (D:ℝ)⁻¹*((D:ℝ)⁻¹)^j * moment (-1) (form P,form b) j := by
  simp only [moment,pairAt,eval_mul,eval_C,mul_pow]
  rw [← intervalIntegral.integral_const_mul]
  congr 1
  funext t; ring


end
end SmalePugh.Proof.Sample
end

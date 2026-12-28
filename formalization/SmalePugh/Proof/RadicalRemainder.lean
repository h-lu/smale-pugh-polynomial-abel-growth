module

public import SmalePugh.Proof.RadicalCoefficients
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A rational error bound on a short interval around zero
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Sample
open SmalePugh.Support
@[expose] public section

open Polynomial Moments


def approx (x : ℝ) := (form terms).eval x / 2^32

theorem radicand {x : ℝ} (hx : |x| ≤ 1/2^100) : 0 < 1-2*x := by
  linarith [le_abs_self x]

theorem terms_pos {x : ℝ} (hx : |x| ≤ 1/2^100) : 1 ≤ (form terms).eval x := by
  have hs : (size terms.tail:ℝ) ≤ 2^55 := by exact_mod_cast terms_size
  have h := mul_le_mul hx ((form_bound (hx.trans (by norm_num)) _).trans hs)
    (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1/2^100)
  rw [← abs_mul] at h
  rw [terms_head,form,eval_add,eval_C,eval_mul,eval_X]
  push_cast
  linarith [(abs_le.mp h).1]

set_option exponentiation.threshold 3600 in
theorem approx_error {x : ℝ} (hx : |x| ≤ 1/2^100) :
    |approx x - Real.sqrt (1-2*x)| ≤ 1/2^3000 := by
  have hs : (size tail:ℝ) ≤ 2^110 := by exact_mod_cast tail_size
  have hb : |x^32 * (form tail).eval x| ≤ 1/2^3000 := by
    rw [abs_mul,abs_pow]
    refine (mul_le_mul (pow_le_pow_left₀ (abs_nonneg x) hx _)
      ((form_bound (hx.trans (by norm_num)) _).trans hs) (abs_nonneg _) (by positivity)).trans ?_
    norm_num
  rw [← factor_eval _ (radicand hx).le,sq_sub_sq,abs_mul] at hb
  have hs' := terms_pos hx
  have hu : 1 ≤ |(form terms).eval x + 2^32 * Real.sqrt (1-2*x)| :=
    le_trans (hs'.trans (le_add_of_nonneg_right (by positivity))) (le_abs_self _)
  have hd : |(form terms).eval x - 2^32 * Real.sqrt (1-2*x)| ≤ 1/2^3000 :=
    (le_mul_of_one_le_left (abs_nonneg _) hu).trans hb
  rw [approx,div_sub' (by norm_num : (2:ℝ)^32 ≠ 0),abs_div]
  exact (div_le_self (abs_nonneg _) (by norm_num)).trans hd


end
end SmalePugh.Proof.Sample
end

module

public import SmalePugh.Proof.PartCounts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# A finite telescoping estimate for the partition generating product
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Fusion
open SmalePugh.Support.Growth
@[expose] public section


open Real Finset

theorem decay_bound {x : ℝ} (hx : 0 < x) (n : ℕ) :
    (∑ j ∈ range n, exp (-(2*x)) ^ j) ≤ 1 + (1/x)^2 := by
  have h : 1 + x^2 ≤ exp (2*x) := by
    rw [two_mul, exp_add]
    have he := mul_self_le_mul_self (show 0 ≤ x+1 by linarith) (add_one_le_exp x)
    nlinarith
  apply (mul_le_mul_iff_left₀ (show 0 < 1-exp (-(2*x)) from
    sub_pos.mpr (exp_lt_one_iff.mpr (by linarith)))).mp
  rw [geom_sum_mul_neg]
  apply (sub_le_self _ (pow_nonneg (exp_pos _).le _)).trans
  rw [exp_neg]
  have he := exp_pos (2*x)
  field_simp
  rw [mul_comm x (2:ℝ)]; linarith

def shift (r i : ℕ) : ℝ := ((i:ℝ)+1+r)/(i+1)
def ratioTerm (r i : ℕ) : ℝ := shift r i / shift r (r+i)

theorem ratio_bound {x : ℝ} (hx : 0 ≤ x) :
    1+x^2 ≤ ((1+x)^2/(1+2*x))^4 := by
  rw [div_pow, le_div_iff₀ (by positivity)]
  apply sub_nonneg.mp
  ring_nf
  positivity

theorem factor_bound {r : ℕ} (hr : 0 < r) (i n : ℕ) :
    (∑ j ∈ range n, decay (2/r) i ^ j) ≤ ratioTerm r i ^ 4 := by
  have hp : 0 < (r : ℝ) := by exact_mod_cast hr
  have hu : 0 < (i:ℝ)+1 := by positivity
  have hx := decay_bound (show 0 < ((i:ℝ)+1)/r by positivity) n
  rw [← mul_div_assoc, mul_div_right_comm, one_div, inv_div] at hx
  apply hx.trans
  apply (ratio_bound (show 0 ≤ (r:ℝ)/(i+1) by positivity)).trans
  apply le_of_eq
  congr 1
  unfold ratioTerm shift
  push_cast
  field_simp
  ring

theorem shift_ge (r i : ℕ) : 1 ≤ shift r i :=
  (le_div_iff₀ (by positivity)).mpr (by linarith [(show 0 ≤ (r:ℝ) by positivity)])

theorem shift_prod (r n : ℕ) :
    ∏ i ∈ range n, shift r i = ((r+n).choose n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, ih, shift, ← mul_div_assoc, div_eq_iff (by positivity),
      show r+(n+1) = r+n+1 by omega]
    have h : (((r+n+1 : ℕ) : ℝ) * ((r+n).choose n)) =
        (((r+n+1).choose (n+1) : ℕ) : ℝ) * (n+1 : ℕ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq (r+n) n
    push_cast at h
    linarith

theorem ratio_prod (r n : ℕ) : (∏ i ∈ range n, ratioTerm r i) ≤ (2:ℝ)^(r+r) := by
  unfold ratioTerm
  rw [prod_div_distrib]
  have hp : 0 < ∏ i ∈ range n, shift r (r+i) :=
    prod_pos fun i _ => lt_of_lt_of_le one_pos (shift_ge _ _)
  have h := prod_range_add (shift r) r n
  rw [add_comm r n, prod_range_add] at h
  apply (div_le_iff₀ hp).mpr
  calc
    _ ≤ (∏ i ∈ range n, shift r i) * ∏ i ∈ range r, shift r (n+i) :=
      le_mul_of_one_le_right (prod_nonneg fun i _ => zero_le_one.trans (shift_ge _ _))
        (one_le_prod₀ fun i _ => shift_ge _ _)
    _ = _ := h
    _ ≤ _ := by
      rw [shift_prod]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_two_pow (r+r) r) hp.le

end
end SmalePugh.Proof.Fusion
end

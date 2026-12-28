module

public import SmalePugh.Proof.PartProduct
import Mathlib.Tactic.Linarith

/-!
# Square-root exponential cost for each partition label
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Fusion
open SmalePugh.Support.Growth
@[expose] public section


open Real Finset

theorem part_cost_aux {r : ℕ} (hr : 0 < r) (n : ℕ) :
    Fintype.card (Nat.Partition n) ≤ exp (8*r + 2/r*n) := by
  apply (mul_le_mul_iff_left₀ (exp_pos (-(2/(r:ℝ)*n)))).mp
  rw [← Real.exp_add, add_neg_cancel_right]
  apply (card_product n (2/(r:ℝ))).trans
  calc
    _ ≤ ∏ i ∈ range n, (ratioTerm r i)^4 := prod_le_prod₀
          (fun i _ => sum_nonneg fun j _ => pow_nonneg (exp_pos _).le _)
          (fun i _ => factor_bound hr i _)
    _ = (∏ i ∈ range n, ratioTerm r i)^4 := prod_pow _ _ _
    _ ≤ ((2:ℝ)^(r+r))^4 := by
      apply pow_le_pow_left₀ _ (ratio_prod r n)
      exact prod_nonneg fun i _ => div_nonneg (zero_le_one.trans (shift_ge _ _))
        (zero_le_one.trans (shift_ge _ _))
    _ ≤ (exp 1 ^ (r+r))^4 :=
      pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by norm_num)
        (by linarith [add_one_le_exp 1]) _) _
    _ = _ := by
      rw [← exp_nat_mul, ← exp_nat_mul]
      push_cast
      ring_nf

theorem part_cost (n : ℕ) :
    Fintype.card (Nat.Partition n) ≤ exp (18 * √n) := by
  by_cases hn : n = 0
  · subst n
    simp
  have hp : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hs : (1 : ℝ) ≤ √n := (Real.one_le_sqrt.mpr hp)
  let r := ⌈√(n:ℝ)⌉₊
  have hlo : √n ≤ (r:ℝ) := Nat.le_ceil _
  have hhi : (r:ℝ) < √n + 1 := Nat.ceil_lt_add_one (by positivity)
  have hr : 0 < (r:ℝ) := by linarith
  apply (part_cost_aux (r := r) (by exact_mod_cast hr) n).trans
  apply exp_le_exp.mpr
  have hm : 2/(r:ℝ)*n ≤ 2*√n := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hr]
    nlinarith [Real.sq_sqrt (show 0 ≤ (n:ℝ) by positivity), Real.sqrt_nonneg (n:ℝ)]
  linarith

end
end SmalePugh.Proof.Fusion
end

module

public import SmalePugh.Proof.GridFormula
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# Integer interpolation at an arbitrary natural number by finite differences
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Fusion
open SmalePugh.Support.Growth
@[expose] public section


open Finset

def deltaPow (u k : ℕ) : ℤ := ((u:ℤ)+1)^k-(u:ℤ)^k

theorem deltaPow_sum (u k : ℕ) :
    deltaPow u k = ∑ i ∈ range k, (u:ℤ)^i * k.choose i := by
  rw [deltaPow, add_pow, sum_range_succ]
  simp

theorem deltaPow_lift {g T : ℕ} {c : Fin g → ℤ}
    (h : ∀ k < g, (T:ℤ)^k = ∑ i, c i * ((i.val:ℤ)^k)) {k : ℕ} (hk : k < g+1) :
    deltaPow T k = ∑ i, c i * deltaPow i.val k := by
  simp_rw [deltaPow_sum, mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [h _ (by have := mem_range.mp hj; omega), sum_mul]
  exact sum_congr rfl fun _ _ => mul_assoc _ _ _

def stepWeights {g : ℕ} (c : Fin g → ℤ) : Fin (g+1) → ℤ :=
  (Fin.cons (α := fun _ => ℤ) 0 c) - (Fin.snoc (α := fun _ => ℤ) c 0)

theorem stepWeights_sum {g : ℕ} (c : Fin g → ℤ) (k : ℕ) :
    ∑ i : Fin (g+1), stepWeights c i * (i.val:ℤ)^k = ∑ i, c i * deltaPow i.val k := by
  simp only [stepWeights, Pi.sub_apply, sub_mul, sum_sub_distrib]
  conv_lhs => lhs; rw [Fin.sum_univ_succ]
  conv_lhs => rhs; rw [Fin.sum_univ_castSucc]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.snoc_castSucc, Fin.snoc_last,
    zero_mul, zero_add, add_zero, Fin.val_succ, Fin.val_castSucc, Nat.cast_add,
    Nat.cast_one, deltaPow, mul_sub, sum_sub_distrib]

theorem integer_eval (g T : ℕ) :
    ∃ c : Fin g → ℤ, ∀ k < g, (T:ℤ)^k = ∑ i, c i * (i.val:ℤ)^k := by
  induction g generalizing T with
  | zero => exact ⟨0, by simp⟩
  | succ g ih =>
    induction T with
    | zero =>
      refine ⟨fun i => if i = 0 then 1 else 0, ?_⟩
      intro k _
      simp
    | succ T prev =>
      obtain ⟨c,hc⟩ := ih T
      obtain ⟨b,hb⟩ := prev
      refine ⟨b + stepWeights c, ?_⟩
      intro k hk
      simp only [Pi.add_apply, add_mul, sum_add_distrib, stepWeights_sum, ← hb k hk,
        ← deltaPow_lift hc hk, Nat.cast_add, Nat.cast_one]
      rw [deltaPow]
      ring

end
end SmalePugh.Proof.Fusion
end

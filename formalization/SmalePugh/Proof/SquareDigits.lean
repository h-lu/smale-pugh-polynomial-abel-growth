module

public import SmalePugh.Proof.IntegerEvaluation
import Mathlib.Tactic.Linarith

/-!
# Packing and interpolating the square of a block of digits
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Fusion
open SmalePugh.Support.Growth
@[expose] public section


open Finset

abbrev Digits (g b : ℕ) := Fin g → Fin b
abbrev ArrayOf (g b : ℕ) := Fin g → Digits g b

variable {g b : ℕ}

def pack (g b : ℕ) : ArrayOf g b ≃ Fin ((b^g)^g) :=
  (show ArrayOf g b ≃ ArrayOf g b from
    ⟨fun x i j => x j i, fun x i j => x j i, fun _ => rfl, fun _ => rfl⟩).trans
    ((Equiv.piCongrRight fun _ : Fin g => finFunctionFinEquiv).trans finFunctionFinEquiv)

def digitsAt (x : Digits g b) (u : ℕ) := ∑ j : Fin g, (x j).val * u^j.val
def combinedAt (H : ℕ) (x : ArrayOf g b) (u : ℕ) :=
  (∑ i : Fin g, digitsAt (x i) u * b^i.val) + H

theorem pack_digits (x : ArrayOf g b) (H : ℕ) :
    combinedAt H x (b^g) = (pack g b x).val + H := by
  change (∑ i, (∑ j, (x i j).val * (b^g)^j.val) * b^i.val) + H =
    (finFunctionFinEquiv (fun j => finFunctionFinEquiv (fun i => x i j))).val + H
  simp only [finFunctionFinEquiv_apply, sum_mul]
  rw [sum_comm]
  simp only [mul_right_comm]

def code (i : Fin g) (a : Bool) := (finProdFinEquiv (i, (Fintype.equivFinOfCardEq
  (show Fintype.card Bool = 2 by decide)) a)).val

theorem code_lt (i : Fin g) (a : Bool) : code i a < g*2 :=
  (finProdFinEquiv (i, (Fintype.equivFinOfCardEq
    (show Fintype.card Bool = 2 by decide)) a)).isLt

def interpolation (g T : ℕ) (J : Fin g → Bool → ℤ) : Prop :=
  ∀ k < g*2, (T:ℤ)^k = ∑ i, ∑ a, J i a * (code i a : ℤ)^k

theorem interpolation_exists (g T : ℕ) : ∃ J, interpolation g T J := by
  obtain ⟨c,hc⟩ := integer_eval (g*2) T
  let w : Fin g × Bool ≃ Fin (g*2) :=
    (Equiv.prodCongr (Equiv.refl _) (Fintype.equivFinOfCardEq (by simp))).trans finProdFinEquiv
  refine ⟨fun i a => c (w (i,a)), ?_⟩
  intro k hk
  rw [hc k hk, ← w.sum_comp (fun i => c i * (i.val:ℤ)^k), Fintype.sum_prod_type]
  rfl

def column (x : ArrayOf g b) (H : ℕ) (j : Fin g) : ℕ :=
  (∑ i : Fin g, (x i j).val * b^i.val) + if j.val = 0 then H else 0

theorem column_sum [NeZero g] (x : ArrayOf g b) (H u : ℕ) :
    (combinedAt H x u : ℤ) = ∑ j, (column x H j : ℤ) * (u:ℤ)^j.val := by
  suffices h : combinedAt H x u = ∑ j, column x H j * u^j.val by exact_mod_cast h
  simp only [combinedAt, column, digitsAt, add_mul, sum_mul, sum_add_distrib]
  rw [sum_comm]
  congr 1
  · exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_right_comm _ _ _
  rw [Fintype.sum_eq_single (0 : Fin g)]
  · simp
  intro j hj
  simp [show j.val ≠ 0 from fun h => hj (Fin.ext h)]

theorem square_eval [NeZero g] {T : ℕ} {J : Fin g → Bool → ℤ}
    (h : interpolation g T J) (x : ArrayOf g b) (H : ℕ) :
    (combinedAt H x T : ℤ)^2 =
      ∑ i, ∑ a, J i a * (combinedAt H x (code i a) : ℤ)^2 := by
  have he (i j : Fin g) (u : ℕ) :
      (column x H i : ℤ) * (u:ℤ)^i.val * ((column x H j : ℤ)*u^j.val) =
      (column x H i : ℤ) * (column x H j : ℤ) * (u:ℤ)^(i.val+j.val) := by
    rw [pow_add]; ring
  simp only [sq, column_sum, sum_mul, mul_sum, he]
  conv_rhs =>
    enter [2,i]
    rw [sum_comm]
    enter [2,j]
    rw [sum_comm]
  conv_rhs =>
    rw [sum_comm]
    enter [2,j]
    rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [h (j.val+i.val) (by omega), mul_sum]
  apply sum_congr rfl
  intro k _
  rw [mul_sum]
  apply sum_congr rfl
  intro a _
  ring

end
end SmalePugh.Proof.Fusion
end

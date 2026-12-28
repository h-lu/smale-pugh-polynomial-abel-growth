module

public import SmalePugh.Proof.SquareDigits
import Mathlib.Tactic.Linarith

/-!
# Short integer labels as partitions with controlled total weight
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Fusion
open SmalePugh.Support.Growth
@[expose] public section


open Finset

variable {w g : ℕ}

def looseBits (x : Fin w → Fin 2) : Multiset ℕ :=
  ∑ i, Multiset.replicate (x i).val (i.val+2)

theorem loose_bound (x : Fin w → Fin 2) : (looseBits x).sum ≤ w*(w+1) := by
  rw [looseBits, Multiset.sum_sum]
  apply le_trans (sum_le_card_nsmul _ _ (w+1) ?_)
  · simp
  intro i _
  rw [Multiset.sum_replicate, smul_eq_mul]
  exact (Nat.mul_le_mul (show (x i).val ≤ 1 by omega)
    (show i.val+2 ≤ w+1 by omega)).trans (by simp)

theorem loose_read (x : Fin w → Fin 2) (i : Fin w) :
    (looseBits x).count (i.val+2) = (x i).val := by
  rw [looseBits, Multiset.count_sum', Fintype.sum_eq_single i]
  · simp
  intro j hj
  have : j.val ≠ i.val := fun he => hj (Fin.ext he)
  simp [Multiset.count_replicate, this]

def packBits (x : Fin w → Fin 2) : Nat.Partition (w*(w+1)) where
  parts := looseBits x + Multiset.replicate (w*(w+1) - (looseBits x).sum) 1
  parts_pos := by
    intro i hi
    rcases Multiset.mem_add.mp hi with hi | hi
    · obtain ⟨j, _, hj⟩ := Multiset.mem_sum.mp hi
      rw [Multiset.eq_of_mem_replicate hj]
      omega
    · rw [Multiset.eq_of_mem_replicate hi]
      decide
  parts_sum := by
    rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
    exact Nat.add_sub_of_le (loose_bound x)

theorem packBits_read (x : Fin w → Fin 2) (i : Fin w) :
    (packBits x).parts.count (i.val+2) = (x i).val := by
  simp [packBits, Multiset.count_replicate, loose_read]

def label (x : Fin (2^w)) := packBits (finFunctionFinEquiv.symm x)

theorem label_injective : Function.Injective (label (w := w)) := by
  intro x y h
  apply finFunctionFinEquiv.symm.injective
  funext i
  apply Fin.ext
  rw [← packBits_read, ← packBits_read]
  unfold label at h
  rw [h]

def readLabel (p : Nat.Partition (w*(w+1))) : ℕ := (Function.invFun (label (w := w)) p).val

theorem label_read (x : Fin (2^w)) : readLabel (label x) = x.val := by
  rw [readLabel, Function.leftInverse_invFun label_injective x]

def bitWidth (g w : ℕ) := g+w+g*2*g
def partWeight (g w : ℕ) := bitWidth g w * (bitWidth g w + 1)

theorem eval_width (x : Digits g (2^w)) {u : ℕ} (hu : u < g*2) :
    digitsAt x u < 2^bitWidth g w := by
  have hu0 : 0 < g*2 := by omega
  apply lt_of_le_of_lt (b := g*(2^w*(g*2)^g))
  · unfold digitsAt
    apply le_trans (sum_le_card_nsmul _ _ (2^w*(g*2)^g) ?_)
    · simp
    intro i _
    exact Nat.mul_le_mul (x i).isLt.le ((Nat.pow_le_pow_left hu.le _).trans
      (Nat.pow_le_pow_right hu0 i.isLt.le))
  · rw [bitWidth, pow_add, pow_add, pow_mul _ (g*2), ← mul_assoc]
    exact Nat.mul_lt_mul_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (by positivity))
      (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _) (by positivity)

end
end SmalePugh.Proof.Fusion
end

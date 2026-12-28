module

public import SmalePugh.Proof.DiagonalPairings
import Mathlib.Tactic.Linarith

/-!
# The two separations of each crossing coefficient
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Fusion
open SmalePugh.Support.Growth
@[expose] public section


open Multiset

def keys {n : ℕ} (i : Bool) (a : Nat.Partition n) : Ends :=
  a.parts.map fun p => (i,p-1)
def bank {n m : ℕ} (a : Nat.Partition n) (b : Nat.Partition m) := keys false a + keys true b

variable {n m : ℕ} (a c : Nat.Partition n) (b d : Nat.Partition m)

theorem keys_mass (i r : Bool) : mass height ((keys i a).map (Prod.mk r)) = n := by
  unfold mass keys
  rw [Multiset.map_map, Multiset.map_map]
  apply Eq.trans _ a.parts_sum
  apply congrArg Multiset.sum
  conv_rhs => rw [← map_id' a.parts]
  apply map_congr rfl
  intro x hx
  exact Nat.sub_add_cancel (a.parts_pos hx)

theorem bank_mass (r : Bool) : mass height ((bank a b).map (Prod.mk r)) = n+m := by
  rw [bank, map_add, mass_add, keys_mass, keys_mass]

theorem bank_normal : normal (bank a b) = normal (keys false a) * normal (keys true b) := by
  apply normal_sum
  intro x hx hy
  obtain ⟨i,_,rfl⟩ := mem_map.mp hx
  obtain ⟨j,_,hj⟩ := mem_map.mp hy
  simp at hj

theorem bank_read (i : Bool) :
    ((bank a b).filter (fun x => x.1 = i)).map (fun x => x.2+1) =
      if i then b.parts else a.parts := by
  cases i <;> simp [bank, keys, filter_map, Multiset.map_map]
  · conv_rhs => rw [← map_id' a.parts]
    apply map_congr rfl
    exact fun x hx => Nat.sub_add_cancel (a.parts_pos hx)
  · conv_rhs => rw [← map_id' b.parts]
    apply map_congr rfl
    exact fun x hx => Nat.sub_add_cancel (b.parts_pos hx)

theorem bank_inj : bank a b = bank c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    constructor
    · apply Nat.Partition.ext
      simpa using ((bank_read a b false).symm.trans (by rw [h, bank_read]; simp))
    · apply Nat.Partition.ext
      simpa using ((bank_read a b true).symm.trans (by rw [h, bank_read]; simp))
  · rintro ⟨rfl,rfl⟩; rfl

def rectangle (a : Nat.Partition n) (b : Nat.Partition m)
    (c : Nat.Partition n) (d : Nat.Partition m) := sectionPoly (bank a b) (bank c d)

theorem rect_degree : (rectangle a b c d).natDegree ≤ 2*(n+m) := by
  unfold rectangle sectionPoly
  apply (wick_degree bond_symm bond_degree _).trans
  rw [mass_add, bank_mass, bank_mass, two_mul]

theorem rect_reflect :
    Polynomial.reflect (2*(n+m)) (rectangle a b c d) = rectangle a d c b := by
  let M := (bank a b).map (Prod.mk false) + (bank c d).map (Prod.mk true)
  have hm : mass height M = 2*(n+m) := by
    unfold M; rw [mass_add, bank_mass, bank_mass, two_mul]
  unfold rectangle sectionPoly
  rw [← hm, wick_rev bond_symm bond_degree bond_symm turn bond_rev]
  simp only [M, bank, keys, map_add, Multiset.map_map, Function.comp_def, turn, Bool.not_true,
    Bool.not_false, Bool.false_eq_true, ↓reduceIte]
  ac_rfl

theorem rect_stripe (s : ℕ) (hs : s ≤ 2*(n+m)) :
    (rectangle a b c d).coeff s = (rectangle a d c b).coeff (2*(n+m)-s) := by
  rw [← rect_reflect a c b d, Polynomial.coeff_reflect, Polynomial.revAt_le (by omega),
    Nat.sub_sub_self hs]

def cross (a : Nat.Partition n) (b : Nat.Partition m)
    (c : Nat.Partition n) (d : Nat.Partition m) (s : ℕ) : ℚ :=
  (normal (keys false a))⁻¹ * (normal (keys true b))⁻¹ * (rectangle a b c d).coeff s

def delta {α : Type} [DecidableEq α] (x y : α) : ℚ := if x = y then 1 else 0

theorem cross_identity : delta a c * delta b d =
    ∑ s : Fin (2*(n+m)+1), cross a b c d s := by
  unfold cross
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range]
  have he := Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (rect_degree a c b d)) 1
  simp only [one_pow, mul_one] at he
  rw [← he, ← mul_inv, ← bank_normal]
  change _ = (normal (bank a b))⁻¹ * value (bank a b) (bank c d)
  by_cases h : a = c ∧ b = d
  · obtain ⟨rfl, rfl⟩ := h
    simp only [delta, ite_eq_left, mul_one]
    exact (inv_mul_cancel₀ (normal_pos _).ne').symm
  · rw [value_mismatch (mt (bank_inj a c b d).mp h), mul_zero]
    unfold delta
    split_ifs <;> simp_all

end
end SmalePugh.Proof.Fusion
end

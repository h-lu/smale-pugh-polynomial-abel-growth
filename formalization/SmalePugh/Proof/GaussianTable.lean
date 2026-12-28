module

public import SmalePugh.Proof.DigitLabels
import Mathlib.Tactic.Linarith

/-!
# The exact signed Gaussian coefficient and monomial at each assignment
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Fusion
open SmalePugh.Support.Growth
@[expose] public section


open Finset Polynomial

def contribute (a : ℕ) : RatPoly := C ((-1:ℚ)^a/4^(a^2)) * X^a

variable {g w : ℕ} [NeZero g]

def rowExp (H : ℕ) (i : Fin g) (x : Digits g (2^w)) : ℕ :=
  digitsAt x ((2^w)^g) * (2^w)^i.val + if i = 0 then H else 0

theorem row_exp_sum (H : ℕ) (x : ArrayOf g (2^w)) :
    ∑ i, rowExp H i (x i) = combinedAt H x ((2^w)^g) := by
  simp [rowExp, sum_add_distrib, combinedAt]

theorem row_exp_lt {n H : ℕ} (h : ((2^w)^g)^g + H ≤ 2^n)
    (i : Fin g) (x : Digits g (2^w)) : rowExp H i x < 2^n := by
  have hx := row_exp_sum H (fun _ => x)
  rw [pack_digits] at hx
  have hs : rowExp H i x ≤ ∑ j, rowExp H j x :=
    single_le_sum (f := fun j => rowExp H j x) (fun _ _ => Nat.zero_le _) (mem_univ i)
  rw [hx] at hs
  exact lt_of_le_of_lt hs (lt_of_lt_of_le
    (Nat.add_lt_add_right (pack g _ (fun _ => x)).isLt _) h)

theorem prod_four {ι : Type} (s : Finset ι) (v : ι → ℤ) :
    ∏ i ∈ s, (4:ℚ)^(-v i) = (4:ℚ)^(-(∑ i ∈ s, v i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi, ih, ← zpow_add₀ (by norm_num), neg_add]

def gaussianCell (w H : ℕ) (J : Fin g → Bool → ℤ) (i : Fin g)
    (x : Digits g (2^w)) (z : Fin g → Bool → Nat.Partition (partWeight g w)) : RatPoly :=
  let r := rowExp H i x
  let v := ∑ a, J i a * (combinePackets w H z a : ℤ)^2
  C ((-1:ℚ)^r * 4^(-v)) * X^r

theorem cell_prod (H : ℕ) {J : Fin g → Bool → ℤ} (h : interpolation g ((2^w)^g) J)
    (x : ArrayOf g (2^w)) :
    (∏ i, gaussianCell w H J i (x i) (fun j => packet j (x j) i)) =
      contribute ((pack g _ x).val + H) := by
  simp only [gaussianCell, combinePackets_eq, prod_mul_distrib, ← map_prod,
    prod_pow_eq_pow_sum, prod_four, row_exp_sum, ← square_eval h x H, pack_digits]
  rw [contribute, zpow_neg, ← Nat.cast_pow, zpow_natCast, div_eq_mul_inv]

def digitTable (w H : ℕ) (J : Fin g → Bool → ℤ) : Tables (digitsCost g w) :=
  fun i z => ∑ x : Digits g (2^w),
    if (show Fin g → Bool → Nat.Partition (partWeight g w) from z.1) = packet i x then gaussianCell w H J i x z.2 else 0

theorem digitTable_eval (H : ℕ) {J : Fin g → Bool → ℤ}
    (h : interpolation g ((2^w)^g) J) :
    gridValue (digitsCost g w) (digitTable w H J) =
    ∑ a : Fin (((2^w)^g)^g), contribute (a.val + H) := by
  have he := mail_sum packet (gaussianCell w H J)
  rw [← (pack g (2^w)).sum_comp (fun a => contribute (a.val+H))]
  apply he.trans
  exact sum_congr rfl fun x _ => cell_prod H h x

theorem digitTable_layer {n H : ℕ} (h : ((2^w)^g)^g + H ≤ 2^n)
    (J : Fin g → Bool → ℤ) (i : Fin g) (z : Ports (digitsCost g w) i) :
    Formula n [((2^w)^g,1)] (digitTable w H J i z) := by
  apply layer_sum (I := Digits g (2^w)) (by simp [Digits])
    (fun x => if (show Fin g → Bool → Nat.Partition (partWeight g w) from z.1) = packet i x then gaussianCell w H J i x z.2 else 0) _ rfl
  intro x
  split
  · rw [Formula]
    exact ⟨_,_,row_exp_lt h i x,rfl⟩
  exact formula_zero _ _

end
end SmalePugh.Proof.Fusion
end

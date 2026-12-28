module

public import SmalePugh.Proof.Rectangle
import Mathlib.Tactic.Linarith

/-!
# Products of the two rational factors in both directions
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Fusion
open SmalePugh.Support.Growth
@[expose] public section


variable {n m : ℕ} (a c : Nat.Partition n) (b d : Nat.Partition m)

def rowIn (s : ℕ) (j : Side s) (p : Nat.Partition s)
    (a : Nat.Partition n) (b : Nat.Partition m) : ℚ :=
  (normal (keys false a))⁻¹ * (normal (keys true b))⁻¹ * active s (j,p) (bank a b)

def rowOut (s : ℕ) (j : Side s) (p : Nat.Partition s)
    (c : Nat.Partition n) (d : Nat.Partition m) : ℚ :=
  residual s (j,p) (bank c d)

def colIn (s : ℕ) (j : Side s) (p : Nat.Partition s)
    (a : Nat.Partition n) (d : Nat.Partition m) : ℚ :=
  (normal (keys false a))⁻¹ * active s (j,p) (bank a d)

def colOut (s : ℕ) (j : Side s) (p : Nat.Partition s)
    (c : Nat.Partition n) (b : Nat.Partition m) : ℚ :=
  (normal (keys true b))⁻¹ * residual s (j,p) (bank c b)

theorem cross_rows (s : ℕ) :
    cross a b c d s = ∑ j : Side s, ∑ p : Nat.Partition s,
      rowIn s j p a b * rowOut s j p c d := by
  rw [cross, rectangle, separate]
  simp only [Finset.mul_sum, rowIn, rowOut, mul_assoc]

theorem cross_cols (s : ℕ) (hs : s ≤ 2*(n+m)) :
    cross a b c d s = ∑ j : Side (2*(n+m)-s), ∑ p : Nat.Partition (2*(n+m)-s),
      colIn _ j p a d * colOut _ j p c b := by
  rw [cross, rect_stripe a c b d s hs, rectangle, separate]
  simp only [Finset.mul_sum, colIn, colOut]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro p _
  ring

end
end SmalePugh.Proof.Fusion
end

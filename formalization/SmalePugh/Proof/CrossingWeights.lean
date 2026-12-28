module

public import SmalePugh.Proof.PairWeight
import Mathlib.Tactic.Linarith

/-!
# Reversal and specialization of the four-corner weights
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Fusion
open SmalePugh.Support.Growth
@[expose] public section


open Polynomial

/-- Type false for the first diagonal, true for the second.
The index p denotes a part of size p+1. -/
abbrev Part := Bool × ℕ
abbrev Corner := Bool × Part

def height (x : Corner) := x.2.2 + 1

def tone (p : ℕ) : RatPoly := C ((p+1 : ℕ) : ℚ) * t^(p+1)
def col (p q : ℕ) : RatPoly := tone p * e p q
def row (p q : ℕ) : RatPoly := reflect (p+1+(q+1)) (col p q)

theorem tone_degree (p : ℕ) : (tone p).natDegree ≤ p+1 :=
  natDegree_mul_le.trans (by simp [t])

theorem col_degree (p q : ℕ) : (col p q).natDegree ≤ p+1+(q+1) :=
  natDegree_mul_le.trans (Nat.add_le_add (tone_degree p) (e_degree p q))

theorem row_degree (p q : ℕ) : (row p q).natDegree ≤ p+1+(q+1) :=
  natDegree_reflect_le.trans (max_le le_rfl (col_degree p q))

theorem row_one (p q : ℕ) : (row p q).eval 1 = 0 := by
  let : Invertible (1 : ℚ) := ⟨1, one_mul _, one_mul _⟩
  have h := eval₂_reflect_mul_pow (RingHom.id ℚ) (1 : ℚ) _ _ (col_degree p q)
  simp only [invOf_one, one_pow, mul_one] at h
  change (row p q).eval 1 = (col p q).eval 1 at h
  rw [h, col, eval_mul, e_at_one, mul_zero]

def along (x y : Part) : RatPoly :=
  if x.1 = y.1 then 0 else if x.1 then row y.2 x.2 else row x.2 y.2

def across (x y : Part) : RatPoly :=
  if x.1 = y.1 then (if x.2 = y.2 then tone x.2 else 0)
  else if x.1 then col y.2 x.2 else col x.2 y.2

def bond (x y : Corner) : RatPoly :=
  if x.1 = y.1 then along x.2 y.2 else across x.2 y.2

def turn (x : Corner) : Corner := (if x.2.1 then !x.1 else x.1, x.2)

theorem along_symm (x y : Part) : along x y = along y x := by
  rcases x with ⟨_|_,p⟩ <;> rcases y with ⟨_|_,q⟩ <;> simp [along]

theorem across_symm (x y : Part) : across x y = across y x := by
  rcases x with ⟨_|_,p⟩ <;> rcases y with ⟨_|_,q⟩
  all_goals by_cases h : p = q
  all_goals simp [across, h, Ne.symm]

theorem bond_symm (x y : Corner) : bond x y = bond y x := by
  unfold bond
  rw [along_symm x.2, across_symm x.2]
  simp only [eq_comm (a := x.1)]

theorem bond_degree (x y : Corner) : (bond x y).natDegree ≤ height x + height y := by
  unfold bond along across height
  split_ifs <;> first
    | exact row_degree _ _
    | exact col_degree _ _
    | rw [add_comm]; exact row_degree _ _
    | rw [add_comm]; exact col_degree _ _
    | exact (tone_degree _).trans (Nat.le_add_right _ _)
    | simp

theorem tone_rev (p : ℕ) : reflect (p+1+(p+1)) (tone p) = tone p := by
  rw [tone, reflect_C_mul_X_pow, revAt_le (by omega), Nat.add_sub_cancel]

theorem bond_rev (x y : Corner) :
    reflect (height x + height y) (bond x y) = bond (turn x) (turn y) := by
  rcases x with ⟨_|_,_|_,p⟩ <;> rcases y with ⟨_|_,_|_,q⟩
  all_goals simp [bond, turn, height, along, across, reflect_zero]
  all_goals first
    | split <;> simp_all [reflect_zero, tone_rev]
    | simp only [row, add_comm (p+1) (q+1), reflect_reflect]

theorem along_one (x y : Part) : (along x y).eval 1 = 0 := by
  unfold along
  split_ifs <;> simp [row_one]

theorem across_one (x y : Part) :
    (across x y).eval 1 = if x = y then (↑(x.2+1 : ℕ) : ℚ) else 0 := by
  rcases x with ⟨_|_,p⟩ <;> rcases y with ⟨_|_,q⟩
  all_goals by_cases h : p = q <;> simp [across, h, col, tone, t, e_at_one]

end
end SmalePugh.Proof.Fusion
end

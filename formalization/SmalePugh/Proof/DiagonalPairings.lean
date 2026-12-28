module

public import SmalePugh.Proof.RowFactors
import Mathlib.Tactic.Linarith

/-!
# The value at one of the matching polynomial
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Fusion
open SmalePugh.Support.Growth
@[expose] public section


open Multiset

theorem draw_count (m : Ends) (x : Part) (c : ℚ) :
    draw m (fun y _ => if x = y then c else 0) = (m.count x : ℚ) * c := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    rw [draw_cons, count_cons, ih]
    by_cases h : x = a <;> simp [h, add_mul, add_comm]

def value (A B : Ends) := (sectionPoly A B).eval 1
def normal (A : Ends) := value A A

theorem part_cons (x : Part) (A B : Ends) :
    sectionPoly (x ::ₘ A) B =
    draw A (fun y r => along x y * sectionPoly r B) +
    draw B (fun y r => across x y * sectionPoly A r) := by
  simp only [sectionPoly, ← opened_initial, opened_part]

theorem value_cons (x : Part) (A B : Ends) :
    value (x ::ₘ A) B =
    (B.count x : ℚ) * (((x.2+1 : ℕ) : ℚ) * value A (B.erase x)) := by
  rw [value, part_cons, Polynomial.eval_add,
    ← Polynomial.coe_evalRingHom, map_draw, map_draw]
  simp only [_root_.map_mul, Polynomial.coe_evalRingHom, along_one, zero_mul, draw_zero,
    zero_add, across_one]
  rw [← draw_count]
  apply draw_congr
  intro y r hr
  by_cases h : x = y
  · subst y; subst B
    rw [erase_cons_head, ite_eq_left rfl, ite_eq_left rfl, value]
  · simp [h]

theorem empty_empty : value 0 0 = 1 := by simp [value, sectionPoly]

theorem empty_cons (x : Part) (B : Ends) : value 0 (x ::ₘ B) = 0 := by
  simp only [value, sectionPoly, map_cons, Multiset.map_zero, zero_add]
  rw [wick_cons bond_symm, draw_map, ← Polynomial.coe_evalRingHom, map_draw]
  apply draw_vanish
  intro y r _
  rw [_root_.map_mul]
  simp [Polynomial.coe_evalRingHom, bond, along_one]

theorem value_mismatch {A B : Ends} (h : A ≠ B) : value A B = 0 := by
  induction A using Multiset.induction_on generalizing B with
  | empty =>
    induction B using Multiset.induction_on with
    | empty => exact (h rfl).elim
    | cons x B _ => exact empty_cons x B
  | cons x A ih =>
    rw [value_cons]
    by_cases hx : x ∈ B
    · rw [ih (B := B.erase x) (by
          intro he
          exact h (by rw [he, cons_erase hx])), mul_zero, mul_zero]
    · simp [count_eq_zero.mpr hx]

theorem normal_cons (x : Part) (A : Ends) :
    normal (x ::ₘ A) =
    ((A.count x : ℚ)+1) * (((x.2+1 : ℕ) : ℚ) * normal A) := by
  simp [normal, value_cons]

theorem normal_pos (A : Ends) : 0 < normal A := by
  induction A using Multiset.induction_on with
  | empty => rw [normal, empty_empty]; exact one_pos
  | cons x A ih =>
    rw [normal_cons]
    exact mul_pos (by positivity) (mul_pos (by positivity) ih)

theorem normal_sum (A B : Ends) (h : ∀ x ∈ A, x ∉ B) :
    normal (A+B) = normal A * normal B := by
  induction A using Multiset.induction_on with
  | empty => simp [normal, empty_empty]
  | cons x A ih =>
    rw [cons_add, normal_cons, count_add, count_eq_zero.mpr (h x (by simp)), add_zero,
      ih (fun y hy => h y (mem_cons_of_mem hy)), normal_cons]
    ring

end
end SmalePugh.Proof.Fusion
end

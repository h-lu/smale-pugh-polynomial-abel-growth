module

public import SmalePugh.Proof.CompactSystem
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# Absolute row bounds and a one-sided bound for the compactified system
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.PF
open SmalePugh.Support
@[expose] public section

open Bern


def mag (l : Co) := l.map (fun a => |a|)

theorem mag_ineq (l : Co) {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) :
    |ev 7 l x| ≤ ev 7 (mag l) x := by
  unfold ev
  rw [abs_mul,abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hx.2.le) 7)]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (sub_nonneg.mpr hx.2.le) _)
  have ha : 0 ≤ arg x := div_nonneg hx.1 (sub_nonneg.mpr hx.2.le)
  induction l with
  | nil => simp [mag,pol,Sample.form]
  | cons a l ih =>
    change |(pol (a::l)).eval (arg x)| ≤ (pol (|a| :: mag l)).eval (arg x)
    simp only [pol_cons,Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_mul,
      Polynomial.eval_X,Int.cast_abs]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul,abs_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left ih ha

def sumRow (v : Idx → Co) := plus (plus (v 0) (v 1)) (v 2)
def signedData (i j : Idx) := if j = i then aData i j else mag (aData i j)
def signedRow (x : ℝ) (i j : Idx) := if j = i then A x i j else |A x i j|

theorem row_le {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) (i : Idx) :
    |A x i 0| + |A x i 1| + |A x i 2| ≤ p x := by
  have h (j : Idx) : ok (minus pData (sumRow (fun k => mag (aData j k)))) = true := by
    fin_cases j <;> decide +kernel
  have hh := ev_le hx 7 (h i)
  rw [sumRow,ev_plus,ev_plus] at hh
  exact le_trans (add_le_add (add_le_add (mag_ineq _ hx) (mag_ineq _ hx)) (mag_ineq _ hx)) hh

theorem signed_row_le {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) (i : Idx) :
    signedRow x i 0 + signedRow x i 1 + signedRow x i 2 ≤ 100*x*p x := by
  have h (j : Idx) : ok (minus (0::times 100 pData) (step (sumRow (signedData j)))) = true := by
    fin_cases j <;> decide +kernel
  have hh := ev_le hx 8 (h i)
  rw [ev_step hx.2 7,sumRow,ev_plus,ev_plus,ev_shift hx.2 7,ev_times,Int.cast_ofNat,
    mul_left_comm] at hh
  have hs (j : Idx) : signedRow x i j ≤ ev 7 (signedData i j) x := by
    unfold signedRow signedData
    split
    · exact le_rfl
    exact mag_ineq _ hx
  exact (add_le_add (add_le_add (hs 0) (hs 1)) (hs 2)).trans (by
    unfold p
    linarith)

theorem dot_bound {v w : Vec} {m c : ℝ}
    (hv : |v 0|+|v 1|+|v 2| ≤ m) (hw : ∀ i, |w i| ≤ c) :
    |dot v w| ≤ m*c := by
  have h (j : Idx) : |v j*w j| ≤ |v j| * c := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hw j) (abs_nonneg _)
  refine (abs_add_le _ _).trans (le_trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add (h 0) (h 1))) (h 2)) ?_)
  rw [← add_mul,← add_mul]
  exact mul_le_mul_of_nonneg_right hv ((abs_nonneg _).trans (hw 0))

theorem signed_dot {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) (i : Idx)
    {v : Vec} {m : ℝ} (hv : ∀ j, |v j| ≤ m) (he : v i = m) :
    dot (A x i) v ≤ 100*x*p x*m := by
  have hm : 0 ≤ m := (abs_nonneg _).trans (hv i)
  have h (j : Idx) : A x i j * v j ≤ signedRow x i j * m := by
    by_cases hj : j = i
    · simp [signedRow,hj,he]
    rw [signedRow,ite_eq_right hj]
    exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hv j) (abs_nonneg _))
  refine (add_le_add (add_le_add (h 0) (h 1)) (h 2)).trans ?_
  rw [← add_mul,← add_mul]
  exact mul_le_mul_of_nonneg_right (signed_row_le hx i) hm

end
end SmalePugh.Proof.PF
end

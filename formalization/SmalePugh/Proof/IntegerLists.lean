module

public import SmalePugh.Support.Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integer coefficient lists and exact sums at integer arguments
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Sample
open SmalePugh.Support
@[expose] public section

open Polynomial Moments


def isum (f : ℕ → ℤ → ℤ) (i : ℕ) (l : List ℤ) : ℤ :=
  List.rec (motive := fun _ => ℕ → ℤ) (fun _ => 0) (fun a _ t k => f k a + t (k+1)) l i

theorem isum_cons (f : ℕ → ℤ → ℤ) (i : ℕ) (a : ℤ) (l : List ℤ) :
    isum f i (a :: l) = f i a + isum f (i+1) l := rfl

def allBelow (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | i+1 => p i && allBelow p i

theorem allBelow_iff (p : ℕ → Bool) (n : ℕ) :
    allBelow p n = true ↔ ∀ i < n, p i = true := by
  induction n with
  | zero => simp [allBelow]
  | succ n ih =>
    rw [allBelow,Bool.and_eq_true,ih]
    exact ⟨fun ⟨h,h'⟩ i hi => (lt_or_eq_of_le (Nat.le_of_lt_succ hi)).elim (h' i)
      (fun e => e.symm ▸ h), fun h => ⟨h n (by omega),fun i hi => h i (by omega)⟩⟩

def entry (l : List ℤ) (i : ℕ) : ℤ := l[i]?.getD 0

theorem isum_spec (f : ℕ → ℤ → ℤ) (l : List ℤ) :
    (isum f 0 l : ℝ) = ∑ i ∈ Finset.range l.length, (f i (entry l i):ℝ) := by
  suffices ∀ k, (isum f k l : ℝ) =
      ∑ i ∈ Finset.range l.length, (f (k+i) (entry l i):ℝ) by simpa using this 0
  induction l with
  | nil => simp [isum]
  | cons a l ih =>
    intro k
    rw [isum_cons,List.length_cons,Int.cast_add,ih,Finset.sum_range_succ']
    simp only [entry,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some,Nat.add_zero,
      show ∀ i, k+1+i = k+(i+1) by intros; omega,add_comm]

def ival (x : ℤ) (l : List ℤ) : ℤ :=
  List.rec (motive := fun _ => ℤ) 0 (fun a _ t => a + x*t) l

theorem ival_cons (x a : ℤ) (l : List ℤ) :
    ival x (a :: l) = a + x*ival x l := rfl

def form : List ℤ → Polynomial ℝ
  | [] => 0
  | z :: t => C (z:ℝ) + X * form t

theorem form_eval (x : ℤ) (l : List ℤ) :
    (form l).eval (x:ℝ) = ival x l := by
  induction l with
  | nil => simp [ival,form]
  | cons a l ih => simp only [form,ival_cons,eval_add,eval_mul,eval_C,eval_X,ih,Int.cast_add,Int.cast_mul]

theorem form_sum (x : ℝ) (l : List ℤ) :
    (form l).eval x = ∑ i ∈ Finset.range l.length, (entry l i:ℝ)*x^i := by
  induction l with
  | nil => simp [form]
  | cons a l ih =>
    rw [form,eval_add,eval_C,eval_mul,eval_X,ih,List.length_cons,Finset.sum_range_succ',
      Finset.mul_sum,add_comm]
    simp only [entry,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some,pow_zero,mul_one,
      pow_succ',mul_left_comm x]

theorem form_deg (l : List ℤ) : (form l).natDegree ≤ l.length - 1 := by
  induction l with
  | nil => simp [form]
  | cons a l ih =>
    rw [form,List.length_cons,Nat.add_sub_cancel]
    apply natDegree_add_le_of_degree_le (by simp)
    cases l with
    | nil => simp [form]
    | cons b l => exact natDegree_mul_le.trans (by rw [natDegree_X]; rw [List.length_cons] at *; omega)

def size : List ℤ → ℤ
  | [] => 0
  | a :: l => |a| + size l

theorem form_bound {x : ℝ} (hx : |x| ≤ 1) (l : List ℤ) :
    |(form l).eval x| ≤ (size l:ℝ) := by
  induction l with
  | nil => simp [form,size]
  | cons a l ih =>
    rw [form,eval_add,eval_mul,eval_C,eval_X,size,Int.cast_add,Int.cast_abs]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hx).trans ih


end
end SmalePugh.Proof.Sample
end

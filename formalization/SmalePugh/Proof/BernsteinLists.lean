module

public import SmalePugh.Proof.IntegerLists
import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Integer numerator arithmetic for rational Bernstein polynomials
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Bern
open SmalePugh.Support
@[expose] public section

open Polynomial

abbrev Co := List ℤ

def plus (l m : Co) : Co :=
  List.rec (motive := fun _ => Co → Co) id
    (fun a _ f t => List.casesOn (motive := fun _ => Co) t (a :: f []) (fun b u => (a+b) :: f u))
    l m

def times (a : ℤ) (l : Co) : Co :=
  List.rec (motive := fun _ => Co) [] (fun b _ f => (a*b) :: f) l

def minus (l m : Co) : Co := plus l (times (-1) m)

def prod (l m : Co) : Co :=
  List.rec (motive := fun _ => Co) [] (fun a _ f => plus (times a m) (0 :: f)) l

def step (l : Co) : Co := plus l (0 :: l)

def binom (n : ℕ) : Co := Nat.rec (motive := fun _ => Co) [1] (fun _ f => step f) n

def diffAux (n : ℤ) (l : Co) : Co :=
  List.rec (motive := fun _ => ℤ → Co) (fun _ => []) (fun a _ f k => (k*a) :: f (k+1)) l n

def diff (n : ℕ) (l : Co) : Co :=
  step (minus (step (diffAux 1 l.tail)) (times n l))

def ok (l : Co) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun a _ b => decide (0 ≤ a) && b) l

abbrev pol := Sample.form

theorem pol_cons (a : ℤ) (l : Co) : pol (a::l) = C (a:ℝ)+X*pol l := Sample.form.eq_2 _ _

theorem pol_plus (l m : Co) : pol (plus l m) = pol l + pol m := by
  induction l generalizing m with
  | nil => change pol m = pol [] + pol m; simp [pol,Sample.form]
  | cons a l ih =>
    cases m with
    | nil =>
      change pol (a :: plus l []) = pol (a :: l) + pol []
      simp [pol,Sample.form] at ih ⊢
      rw [ih,Sample.form,add_zero]
    | cons b m =>
      change pol ((a+b) :: plus l m) = pol (a :: l) + pol (b :: m)
      rw [pol_cons,pol_cons,pol_cons,ih,Int.cast_add,map_add]
      ring

theorem pol_times (a : ℤ) (l : Co) : pol (times a l) = C (a:ℝ) * pol l := by
  induction l with
  | nil => simp [times,pol,Sample.form]
  | cons b l ih =>
    change pol ((a*b)::times a l) = C (a:ℝ) * pol (b::l)
    rw [pol_cons,pol_cons,ih,Int.cast_mul,map_mul]; ring

theorem pol_minus (l m : Co) : pol (minus l m) = pol l - pol m := by
  simp [minus,pol_plus,pol_times,sub_eq_add_neg]

theorem pol_prod (l m : Co) : pol (prod l m) = pol l * pol m := by
  induction l with
  | nil => simp [prod,pol,Sample.form]
  | cons a l ih =>
    change pol (plus (times a m) (0::prod l m)) = pol (a::l)*pol m
    rw [pol_plus,pol_times,pol_cons,pol_cons,ih,Int.cast_zero,map_zero]
    ring

theorem pol_step (l : Co) : pol (step l) = (1+X)*pol l := by
  rw [step,pol_plus,pol_cons,Int.cast_zero,map_zero]; ring

theorem pol_binom (n : ℕ) : pol (binom n) = (1+X:ℝ[X])^n := by
  induction n with
  | zero => simp [binom,pol,Sample.form]
  | succ n ih =>
    change pol (step (binom n)) = _
    rw [pol_step,ih,pow_succ']

theorem pol_diffAux (l : Co) (a : ℤ) :
    pol (diffAux a l) = C (a:ℝ)*pol l + X*derivative (pol l) := by
  induction l generalizing a with
  | nil => simp [diffAux,pol,Sample.form]
  | cons b l ih =>
    change pol ((a*b) :: diffAux (a+1) l) = _
    rw [pol_cons,ih,pol_cons,
      map_add,derivative_C,derivative_mul,derivative_X,Int.cast_mul,map_mul,Int.cast_add,
      map_add,Int.cast_one,map_one]
    ring

theorem pol_tail (l : Co) : pol (diffAux 1 l.tail) = derivative (pol l) := by
  cases l with
  | nil => simp [diffAux,pol,Sample.form]
  | cons b l => simp [pol_diffAux,pol,Sample.form,derivative_mul]

theorem pol_diff (n : ℕ) (l : Co) : pol (diff n l) =
    (1+X)*((1+X)*derivative (pol l) - C (n:ℝ) * pol l) := by
  rw [diff,pol_step,pol_minus,pol_step,pol_tail,pol_times,Int.cast_natCast]

theorem pol_ok {l : Co} (h : ok l = true) {z : ℝ} (hz : 0 ≤ z) : 0 ≤ (pol l).eval z := by
  induction l with
  | nil => simp [pol,Sample.form]
  | cons b l ih =>
    change (decide (0 ≤ b) && ok l) = true at h
    rw [Bool.and_eq_true,decide_eq_true_eq] at h
    rw [pol_cons,eval_add,eval_mul,eval_C,eval_X]
    exact add_nonneg (by exact_mod_cast h.1) (mul_nonneg hz (ih h.2))


end
end SmalePugh.Proof.Bern
end

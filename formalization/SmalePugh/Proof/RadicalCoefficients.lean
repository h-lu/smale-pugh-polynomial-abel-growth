module

public import SmalePugh.Proof.IntegerLists
import Mathlib.Tactic.Linarith

/-!
# An integral polynomial square with a prescribed zero of the error
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Sample
open SmalePugh.Support
@[expose] public section

open Polynomial Moments


def add : List ℤ → List ℤ → List ℤ
  | [], b => b
  | a, [] => a
  | a :: t, b :: u => (a+b) :: add t u

def mul (l : List ℤ) : List ℤ → List ℤ
  | [] => []
  | a :: t => add (l.map (a * ·)) (0 :: mul l t)

theorem form_add (l m : List ℤ) : form (add l m) = form l + form m := by
  induction l generalizing m with
  | nil => simp [add,form]
  | cons a l ih =>
    cases m with
    | nil => simp [add,form]
    | cons b m => rw [add,form,ih,form,form,Int.cast_add,map_add]; ring

theorem form_scale (a : ℤ) (l : List ℤ) : form (l.map (a * ·)) = C (a:ℝ) * form l := by
  induction l with
  | nil => simp [form]
  | cons b l ih => rw [List.map_cons,form,form,ih,Int.cast_mul,map_mul]; ring

theorem form_mul (l m : List ℤ) : form (mul l m) = form l * form m := by
  induction m with
  | nil => simp [mul,form]
  | cons a t ih =>
    rw [mul,form_add,form_scale,form,form,ih,Int.cast_zero,map_zero]
    ring

theorem form_pad (t : List ℤ) (n : ℕ) :
    form (List.replicate n 0 ++ t) = X^n * form t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,form,ih]
    simp [pow_succ',mul_assoc]

/-- Coefficients, in ascending order. The common denominator is 2^32. -/
def terms : List ℤ :=
  [4294967296, -4294967296, -2147483648, -2147483648, -2684354560, -3758096384,
   -5637144576, -8858370048, -14394851328, -23991418880, -40785412096, -70447529984,
   -123283177472, -218116390912, -389493555200, -701088399360, -1270722723840,
   -2317200261120, -4248200478720, -7825632460800, -14477420052480, -26886637240320,
   -50106914856960, -93678145167360, -175646522188800, -330215461714944, -622329139385856,
   -1175510596617728, -2225073629312128, -4219967228005760, -8017937733210944,
   -15259946008369216]

def error := add (mul terms terms) [-(2^64), 2^65]
def tail := error.drop 32

theorem terms_length : terms.length = 32 := rfl
theorem terms_head : terms = 2^32 :: terms.tail := by decide +kernel
theorem terms_size : size terms.tail ≤ 2^55 := by decide +kernel

set_option maxRecDepth 4096 in
theorem error_factor : error = List.replicate 32 0 ++ tail := by decide +kernel

set_option maxRecDepth 4096 in
theorem tail_size : size tail ≤ 2^110 := by decide +kernel

theorem factor_eval (x : ℝ) (hx : 0 ≤ 1-2*x) :
    (form terms).eval x ^ 2 - (2^32 * Real.sqrt (1-2*x))^2 =
      x^32 * (form tail).eval x := by
  have h := congrArg (fun l => (form l).eval x) error_factor
  simp only [error,form_add,form_mul,form_pad,form,eval_add,eval_C,eval_mul,eval_pow,eval_X,
    eval_zero] at h
  push_cast at h
  rw [mul_pow,Real.sq_sqrt (by linarith)]
  linarith


end
end SmalePugh.Proof.Sample
end

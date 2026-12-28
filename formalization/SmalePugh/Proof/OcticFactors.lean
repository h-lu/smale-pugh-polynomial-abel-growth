module

public import SmalePugh.Proof.OcticTransfer
import Mathlib.Tactic.Linarith

/-!
# Integral factors and coefficient recurrences for the finite octic witnesses
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Weight
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Cub Inverse Polynomial
open scoped ContDiff


namespace Factors

/-- The entries are the coefficients of the quadratic in descending order. -/
abbrev Quad := ℤ × ℤ × ℤ

def safe (y : Quad) : Prop := 0 < y.1 ∧ y.2.1^2 < 4*y.1*y.2.2

def poly (y : Quad) : Polynomial ℝ := C (y.1:ℝ)*X^2 + C (y.2.1:ℝ)*X+C (y.2.2:ℝ)

def quad : List Quad → Polynomial ℝ
  | [] => 1
  | y::ys => poly y * quad ys

def lin : List ℤ → List Quad → Polynomial ℝ
  | [], ys => quad ys
  | x::xs, ys => (X-C (x:ℝ))*lin xs ys

def shift (a : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => a n

def qcoef : List Quad → ℕ → ℤ
  | [], n => if n = 0 then 1 else 0
  | y::ys, n =>
      let a := qcoef ys
      y.1*shift (shift a) n + y.2.1*shift a n + y.2.2*a n

def icoef : List ℤ → List Quad → ℕ → ℤ
  | [], ys, n => qcoef ys n
  | x::xs, ys, n => shift (icoef xs ys) n - x*icoef xs ys n

theorem x_shift {p : Polynomial ℝ} {a : ℕ → ℤ} (h : ∀ n, p.coeff n = (a n:ℝ))
    (n : ℕ) : (X*p).coeff n = (shift a n:ℝ) := by
  cases n with
  | zero => simp [shift]
  | succ n => rw [shift,coeff_X_mul,h]

theorem quad_coeff (ys : List Quad) (n : ℕ) : (quad ys).coeff n = (qcoef ys n:ℝ) := by
  induction ys generalizing n with
  | nil => simp [quad,qcoef,coeff_one]
  | cons y ys ih =>
    rw [quad,poly,add_mul,add_mul,mul_assoc,mul_assoc,pow_two,mul_assoc]
    simp only [coeff_add,coeff_C_mul,x_shift (x_shift ih),x_shift ih,ih,qcoef]
    push_cast
    rfl

theorem int_coeff (xs : List ℤ) (ys : List Quad) (n : ℕ) :
    (lin xs ys).coeff n = (icoef xs ys n:ℝ) := by
  induction xs generalizing n with
  | nil => exact quad_coeff _ _
  | cons x xs ih =>
    rw [lin,sub_mul,coeff_sub,coeff_C_mul,x_shift ih,ih,icoef]
    push_cast; rfl

theorem quad_deg (ys : List Quad) : (quad ys).natDegree ≤ 2*ys.length := by
  induction ys with
  | nil => simp [quad]
  | cons y ys ih =>
    have h : (poly y).natDegree ≤ 2 := by
      unfold poly
      compute_degree
    rw [quad,List.length_cons]
    exact natDegree_mul_le.trans (by omega)

theorem lin_deg (xs : List ℤ) (ys : List Quad) :
    (lin xs ys).natDegree ≤ xs.length+2*ys.length := by
  induction xs with
  | nil => simpa [lin] using quad_deg ys
  | cons x xs ih =>
    rw [lin,List.length_cons]
    apply natDegree_mul_le.trans
    rw [natDegree_X_sub_C]
    omega

end Factors

end
end SmalePugh.Proof.Weight
end

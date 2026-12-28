module

public import SmalePugh.Proof.TaylorIdentity
public import SmalePugh.Support.Weighted
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.Linarith

/-!
# Cubic coefficients, means and the three primitives with zero endpoints
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Cub
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Polynomial

abbrev Col := Fin 4 → ℝ

theorem eval_U (t : ℝ) : U.eval t = 1-t^2 := by simp [U]
theorem eval_M (t : ℝ) : M.eval t = t*(1-t^2) := by simp [M,eval_U]
theorem eval_L (t : ℝ) : L.eval t = (t^2+1/7)*(1-t^2) := by simp [L,eval_U]
theorem eval_V (t : ℝ) : V.eval t = 1-t^2-77/4*((t^2+1/7)*(1-t^2)) := by
  simp [V,eval_U,eval_L]

theorem deriv_U (t : ℝ) : U.derivative.eval t = -2*t := by
  simp [U,derivative_pow]
theorem deriv_M (t : ℝ) : M.derivative.eval t = 1-3*t^2 := by
  simp [M,eval_U,deriv_U]
  ring
theorem deriv_L (t : ℝ) : L.derivative.eval t = 12/7*t-4*t^3 := by
  simp [L,eval_U,deriv_U,derivative_pow]
  ring
theorem deriv_V (t : ℝ) : V.derivative.eval t = -35*t+77*t^3 := by
  simp [V,deriv_U,deriv_L]
  ring

theorem eval_cubic (v : Col) (t : ℝ) :
    (cubic v).eval t = v 0 + v 1*t + v 2*t^2 + v 3*t^3 := by
  simp [cubic,Fin.sum_univ_succ,Fin.val_succ]
  ring

def column (q w h a : ℝ) : Col := ![q+a, -35*w+12/7*h, -3*q, 77*w-4*h]
def first (v : Col) : ℝ := -v 2/3
def second (v : Col) : ℝ := -v 1/2-3*v 3/14
def third (v : Col) : ℝ := (77 * second v-v 3)/4
def average (v : Col) : ℝ := v 0 + v 2/3

@[simp] theorem first_column (q w h a : ℝ) : first (column q w h a) = q := by
  simp [first,column]
@[simp] theorem second_column (q w h a : ℝ) : second (column q w h a) = w := by
  simp [second,column]; ring
@[simp] theorem third_column (q w h a : ℝ) : third (column q w h a) = h := by
  rw [third,second_column]; simp [column]
@[simp] theorem average_column (q w h a : ℝ) : average (column q w h a) = a := by
  simp [average,column]; ring

theorem column_inv (v : Col) : column (first v) (second v) (third v) (average v) = v := by
  funext i
  fin_cases i <;> simp [column,first,second,third,average] <;> ring

theorem primitive_column (q w h a : ℝ) :
    (primitive q w h).derivative + C a = cubic (column q w h a) := by
  apply Polynomial.funext
  intro t
  simp [primitive,eval_cubic,column,deriv_M,deriv_V,deriv_L]
  ring

theorem primitive_ends (q w h : ℝ) : Moments.ends (-1) (primitive q w h) := by
  norm_num [Moments.ends,primitive,eval_M,eval_V,eval_L]

theorem integral_derivative (p : Polynomial ℝ) (a b : ℝ) :
    (∫ t in a..b, p.derivative.eval t) = p.eval b - p.eval a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => p.hasDerivAt t)
    (p.derivative.continuous.intervalIntegrable _ _)

theorem prescribed_mean {P : Polynomial ℝ} (h : Moments.ends (-1) P) (a : ℝ) :
    mean (P.derivative+C a) = a := by
  simp only [mean,eval_add,eval_C]
  rw [intervalIntegral.integral_add (P.derivative.continuous.intervalIntegrable _ _)
    intervalIntegrable_const,integral_derivative,h.1,h.2,intervalIntegral.integral_const,smul_eq_mul]
  ring

theorem U_linear : U = V + C (77/4)*L := by rw [V,sub_add_cancel]

end
end SmalePugh.Proof.Cub
end

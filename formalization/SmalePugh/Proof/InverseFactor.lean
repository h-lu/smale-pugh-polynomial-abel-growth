module

public import SmalePugh.Proof.PrimitiveBasis
import Mathlib.Tactic.Linarith

/-!
# An inverse integrating factor for the real Abel equation
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Variation
open SmalePugh.Support
@[expose] public section

open Polynomial Moments Arc


variable {a r : ℝ} {A B x : Arc a 1 ℝ}

def factor (A B x : Arc a 1 ℝ) : Arc a 1 ℝ :=
  E (-J (A*x^2+B*x))

theorem factor_pos (A B x : Arc a 1 ℝ) (t : uIcc a 1) : 0 < factor A B x t := by
  rw [factor,E_apply,← Real.exp_eq_exp_ℝ]
  exact Real.exp_pos _

theorem factor_initial (A B x : Arc a 1 ℝ) : factor A B x (initial a 1) = 1 := by
  simp [factor,J_initial,NormedSpace.exp_zero]

theorem factor_mul (hx : IVP A B r x) : x * factor A B x = Arc.const a 1 r := by
  unfold factor
  conv => lhs; lhs; rw [hx.factor]
  rw [mul_assoc,E_cancel,mul_one]

theorem factor_value (hx : IVP A B r x) (t : uIcc a 1) :
    x t * factor A B x t = r := by
  simpa only [ContinuousMap.mul_apply,const_apply] using DFunLike.congr_fun (factor_mul hx) t

theorem square_rate (hx : IVP A B r x) :
    Rate (factor A B x * factor A B x)
      (((-2*r^2):ℝ) • A + (-2*r:ℝ) • (B*factor A B x)) := by
  refine (((rate_J (A*x^2+B*x)).neg.exp).mul
    ((rate_J (A*x^2+B*x)).neg.exp)).congr ?_
  ext t
  change ((factor A B x * -(A*x^2+B*x))*factor A B x +
    factor A B x*(factor A B x * -(A*x^2+B*x))) t = _
  simp only [ContinuousMap.mul_apply,ContinuousMap.add_apply,ContinuousMap.smul_apply,
    ContinuousMap.neg_apply,ContinuousMap.pow_apply,smul_eq_mul]
  rw [← factor_value hx t]
  ring

theorem square_value (hx : IVP A B r x) (t : uIcc a 1) :
    factor A B x t ^ 2 - 1 =
      -2*r^2*J A t + -2*r*J (B*factor A B x) t := by
  have hh := (square_rate hx).integral t
  simpa only [map_add,map_smul,ContinuousMap.add_apply,ContinuousMap.smul_apply,
    smul_eq_mul,ContinuousMap.mul_apply,factor_initial,mul_one,sq] using hh.symm

theorem endpoint_sign (hx : IVP A B r x) (hr : r ≠ 0) {v : ℝ}
    (ha : J A (final a 1) = 0) (hb : 0 < v * J (B*factor A B x) (final a 1)) :
    0 < v * (x (final a 1) - r) := by
  let t := final a 1
  let y := factor A B x t
  have he : x t * y = r := factor_value hx t
  have hy : 0 < y := factor_pos _ _ _ _
  have hs := square_value hx t
  rw [show J A t = 0 from ha,mul_zero,zero_add] at hs
  have hmul : 0 < r * x t := by
    rw [← he,mul_right_comm,← sq]
    exact mul_pos (sq_pos_of_ne_zero (left_ne_zero_of_mul (he.symm ▸ hr : x t*y ≠ 0))) hy
  have H : v * (x t-r)*(1+y) = 2*(r*x t)*(v * J (B*factor A B x) t) := by
    change y^2-1 = _ at hs
    linear_combination -v*x t*hs + v*(1+y)*he
  exact pos_of_mul_pos_left (H.symm ▸ mul_pos (mul_pos (by norm_num) hmul) hb) (by positivity)

end
end SmalePugh.Proof.Variation
end

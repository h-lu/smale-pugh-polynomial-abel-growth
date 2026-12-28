module

public import SmalePugh.Proof.QuarticInverse
import Mathlib.Tactic.Linarith

/-!
# Alternating primitive values on two- and four-point fibers
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Radical
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Polynomial Cub

def pairEq (u v : ℝ) := (u+v)*(u^2+v^2-116)+256

def pairSign (r : ℝ) := 7*r^2 - 50*r - 896
def fourSign (r : ℝ) := 7*r^4 - 828*r^2 + 16384
def levelNum (r : ℝ) := (r^2-4)*((r-11)^2+7)*((r+11)^2+7)

theorem pair_zero {u v : ℝ} (hne : u ≠ v) (he : Y u = Y v) : pairEq u v = 0 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
  unfold pairEq
  unfold Y at he
  linear_combination -he

theorem pair_diff {u v : ℝ} (h : pairEq u v = 0) :
    -(u+v)*(G u - G v) = 2*(v-u)*(-(u+v)-2)*pairSign (-(u+v)) := by
  unfold G pairSign
  unfold pairEq at h
  linear_combination 14*(u-v)*h

theorem pair_level {u v : ℝ} (h : pairEq u v = 0) :
    4*(-(u+v))^2*Y u = levelNum (-(u+v)) := by
  unfold Y levelNum
  unfold pairEq at h
  linear_combination (-5*u^3-9*u^2*v-5*u*v^2+116*u-v^3+116*v+256)*h

theorem pair_sum {u v : ℝ} (h : pairEq u v = 0) :
    (u+v)*(G u+G v) =
      14*(u+v)^4 - 1656*(u+v)^2 + 13184*(u+v) + 32768 := by
  unfold G
  unfold pairEq at h
  linear_combination -(42*(u+v)+128)*h

theorem triple_zero {u v w : ℝ} (hv : pairEq u v = 0) (hw : pairEq u w = 0) (h : v ≠ w) :
    u^2+v^2+w^2+u*v+u*w+v*w-116 = 0 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr h)
  unfold pairEq at *
  linear_combination hv - hw

theorem four_diff {u v w z : ℝ} (huv : u < v) (hvw : v < w) (hwz : w < z)
    (ev : Y u = Y v) (ew : Y u = Y w) (ez : Y u = Y z) :
    -(u+w)*(G u-G v+G w-G z) = -4*fourSign (-(u+w)) := by
  have hv := pair_zero huv.ne ev
  have hw := pair_zero (huv.trans hvw).ne ew
  have hz := pair_zero ((huv.trans hvw).trans hwz).ne ez
  have ha := triple_zero hv hw hvw.ne
  have hb := triple_zero hv hz (hvw.trans hwz).ne
  have he : v+z = -(u+w) := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hwz.ne)
    linear_combination ha - hb
  have h₁ := pair_sum hw
  have h₂ := pair_sum (pair_zero (hvw.trans hwz).ne (ev.symm.trans ez))
  rw [he] at h₂
  unfold fourSign
  linear_combination -h₁ - h₂

theorem pair_small {u v : ℝ} (huv : u < v) (he : Y u = Y v)
    (hy : 0 < Y u) (hr : -(u+v) ∈ Icc 1 3) : G u-G v < 0 := by
  have hz := pair_zero huv.ne he
  let r := -(u+v)
  have hr' : 0 < r := lt_of_lt_of_le (by norm_num) hr.1
  have h2 : 2 < r := by
    have hl : 0 < levelNum r := (pair_level hz) ▸
      (show 0 < 4*(-(u+v))^2*Y u by change 0 < 4*r^2*Y u; positivity)
    unfold levelNum at hl
    have hp : 0 < r^2-4 := pos_of_mul_pos_left (pos_of_mul_pos_left hl (by positivity))
      (by positivity)
    nlinarith
  have hs : pairSign r < 0 := by
    unfold pairSign
    have hh : r ≤ 3 := hr.2
    nlinarith
  have h := pair_diff hz
  exact neg_of_mul_neg_right (show r*(G u-G v) < 0 by
    rw [show r*(G u-G v) = 2*(v-u)*(r-2)*pairSign r from h]
    exact mul_neg_of_pos_of_neg (by have := sub_pos.mpr huv; have := sub_pos.mpr h2; positivity) hs)
    hr'.le

end
end SmalePugh.Proof.Radical
end

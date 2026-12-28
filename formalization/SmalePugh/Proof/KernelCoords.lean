module

public import SmalePugh.Proof.CompactReduction
public import SmalePugh.Proof.PrimitiveBasis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The compact coordinate on the positive reciprocal axis
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.PF
open SmalePugh.Support
@[expose] public section

open Bern


open Cubic Cubic.Kernels

def scale (y : ℝ) := (Real.sqrt (y^2+2))⁻¹
def coord (y : ℝ) := 1-y*scale y

theorem scale_pos (y : ℝ) : 0 < scale y := by unfold scale; positivity

theorem scale_eq (y : ℝ) : scale y^2*(y^2+2) = 1 := by
  rw [scale,inv_pow,Real.sq_sqrt (by positivity),inv_mul_cancel₀ (by positivity)]

theorem scale_deriv (y : ℝ) : HasDerivAt scale (-y*scale y^3) y := by
  have hp : 0 < y^2+2 := by positivity
  have hn := (Real.sqrt_pos.mpr hp).ne'
  convert ((((hasDerivAt_id' y).fun_pow 2).add_const 2).sqrt hp.ne').inv hn using 1
  · rfl
  unfold scale
  norm_num; field_simp

theorem coord_deriv (y : ℝ) : HasDerivAt coord (-2*scale y^3) y := by
  convert ((hasDerivAt_id' y).mul (scale_deriv y)).const_sub 1 using 1
  · rfl
  linear_combination -(scale y)*(scale_eq y)

theorem scale_cont : Continuous scale := continuous_iff_continuousAt.mpr fun y =>
  (scale_deriv y).continuousAt

theorem coord_cont : Continuous coord := continuous_iff_continuousAt.mpr fun y =>
  (coord_deriv y).continuousAt

theorem coord_pos (y : ℝ) : 0 < coord y := by
  rw [coord,sub_pos,scale,← div_eq_mul_inv,div_lt_one (by positivity)]
  nlinarith [Real.sq_sqrt (by positivity : (0:ℝ) ≤ y^2+2),Real.sqrt_nonneg (y^2+2)]

theorem coord_mem {y : ℝ} (hy : 0 < y) : coord y ∈ Ioo (0:ℝ) 1 :=
  ⟨coord_pos _,sub_lt_self _ (mul_pos hy (scale_pos _))⟩

theorem coord_rad (y t : ℝ) : rad (coord y) t = scale y^2*(y^2+W.eval t) := by
  unfold rad coord
  linear_combination -(W.eval t/2)*(scale_eq y)

theorem root_pos {y t : ℝ} (hy : 0 < y) (ht : t ∈ seg) :
    0 < y^2 + W.eval t := add_pos_of_pos_of_nonneg (sq_pos_of_pos hy) (W_bounds ht).1

theorem scaled_period (y : ℝ) (i : Idx) : scale y * periods (coord y) i =
    ∫ t in (-1:ℝ)..1, t^i.val/Real.sqrt (y^2+W.eval t) := by
  rw [periods,← intervalIntegral.integral_const_mul]
  congr 1; funext t
  rw [kernel,coord_rad,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (scale_pos _).le]
  have hn := (scale_pos y).ne'
  rw [div_mul_eq_div_div,← mul_div_assoc,mul_div_cancel₀ _ hn]

theorem coord_zero : coord 0 = 1 := by simp [coord]

theorem coord_limit : Tendsto coord atTop (𝓝 0) := by
  have h : Tendsto (fun y : ℝ => 1-1/Real.sqrt (1+2/y^2)) atTop (𝓝 (1-1/Real.sqrt (1+2/(1:ℝ)*0))) :=
    by
      have ht := (tendsto_pow_atTop (by decide : 2 ≠ 0) (α := ℝ)).inv_tendsto_atTop
      simp only [div_eq_mul_inv,mul_one,inv_one]
      exact tendsto_const_nhds.sub (tendsto_const_nhds.mul
        ((tendsto_const_nhds.add (tendsto_const_nhds.mul ht)).sqrt.inv₀ (by norm_num)))
  norm_num at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy
  rw [coord,scale,show 1+2/y^2 = (y^2+2)/y^2 by field_simp,Real.sqrt_div (by positivity),
    Real.sqrt_sq hy.le]
  field_simp

end
end SmalePugh.Proof.PF
end

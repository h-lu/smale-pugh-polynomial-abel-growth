module

public import SmalePugh.Proof.RadicalLevel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The asymptotic line of the radical at infinity
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.PF
open SmalePugh.Support
@[expose] public section

open Bern

open Cubic Cubic.Kernels Polynomial


theorem root_remainder {y t : ℝ} (hy : 0 < y) (ht : t ∈ seg) :
    |Real.sqrt (y^2+W.eval t)-y| ≤ 16/y := by
  have hp := root_pos hy ht
  have hs := Real.sq_sqrt hp.le
  have hn := Real.sqrt_nonneg (y^2+W.eval t)
  have hr : y ≤ Real.sqrt (y^2+W.eval t) := by nlinarith [(W_bounds ht).1]
  rw [abs_of_nonneg (sub_nonneg.mpr hr),le_div_iff₀ hy]
  nlinarith [(W_bounds ht).2,mul_nonneg hn (sub_nonneg.mpr hr)]

theorem F_line (f : Polynomial ℝ) :
    Tendsto (fun y => F f y - (∫ t in (-1:ℝ)..1, f.eval t)*y) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn
    f.continuous.continuousOn
  have hc : 0 ≤ C := (norm_nonneg _).trans (hC 0 (by constructor <;> norm_num))
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    ((tendsto_const_nhds (x := C*32)).div_atTop tendsto_id)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy
  have h₁ : IntervalIntegrable (fun t => f.eval t * Real.sqrt (y^2+W.eval t)) MeasureTheory.volume (-1) 1 :=
    (f.continuous.mul (continuous_const.add W.continuous).sqrt).intervalIntegrable _ _
  have h₂ : IntervalIntegrable (fun t => f.eval t*y) MeasureTheory.volume (-1) 1 :=
    (f.continuous.mul continuous_const).intervalIntegrable _ _
  rw [F,← intervalIntegral.integral_mul_const,← intervalIntegral.integral_sub h₁ h₂]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C*(16/y)) ?_).trans_eq ?_
  · intro t ht
    have ht' : t ∈ seg := by
      rw [uIoc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at ht
      exact Ioc_subset_Icc_self ht
    rw [← mul_sub,norm_mul]
    exact mul_le_mul (hC t ht') (root_remainder hy ht') (norm_nonneg _) hc
  norm_num; ring

theorem level_line (a : Vec) :
    Tendsto (fun y => level a y-2*a 0*y) atTop (𝓝 0) := by
  simpa only [level,polynomial_mean] using F_line (numer a)

theorem level_residual (a : Vec) :
    Tendsto (fun y => level a y-a 0*F 1 y) atTop (𝓝 0) := by
  have h : Tendsto (fun y => F 1 y-2*y) atTop (𝓝 0) := by
    have he : (∫ t in (-1:ℝ)..1, (1:Polynomial ℝ).eval t) = 2 := by norm_num
    simpa only [he] using F_line 1
  have hh := (level_line a).sub (h.const_mul (a 0))
  rw [mul_zero,sub_zero] at hh
  exact hh.congr (fun _ => by ring)

theorem level_zero {a : Vec} (ha : a 0 = 0) : Tendsto (level a) atTop (𝓝 0) := by
  simpa only [ha,mul_zero,zero_mul,sub_zero] using level_line a

theorem level_grows {a : Vec} (ha : 0 < a 0) : Tendsto (level a) atTop atTop := by
  have hh := (tendsto_id.const_mul_atTop (mul_pos (by norm_num : (0:ℝ) < 2) ha)).atTop_add
    (level_line a)
  exact hh.congr (fun _ => by simp)

end
end SmalePugh.Proof.PF
end

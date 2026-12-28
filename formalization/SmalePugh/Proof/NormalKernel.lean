module

public import SmalePugh.Proof.KernelMinors
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Normalized period coordinates and the limit at infinity
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.PF
open SmalePugh.Support
@[expose] public section

open Bern

open Cubic Cubic.Kernels Polynomial


variable {K : ℝ → Vec} {y : ℝ}

def ratio (K : ℝ → Vec) (i : Idx) (y : ℝ) := K y i / K y 0

theorem Regular.positive (h : Regular K) (hy : 0 ≤ y) : 0 < K y 0 := by
  have hm (t : ℝ) : 0 < Real.sqrt (t^2+16) := by positivity
  have hc : Continuous (fun z : ℝ => 2/Real.sqrt (z^2+16)) :=
    continuous_const.div ((continuous_id'.pow 2).add continuous_const).sqrt (fun z => (hm z).ne')
  refine lt_of_lt_of_le (div_pos (by norm_num) (hm y))
    (extend_le hy hc.continuousAt (h.analytic y hy 0).continuousAt ?_)
  intro z hz
  rw [h.eq z hz,show basis 0 = 1 by rfl,raw]
  have he := intervalIntegral.integral_mono_on (by norm_num : (-1:ℝ) ≤ 1)
    (μ := MeasureTheory.volume) (f := fun _ => 1/Real.sqrt (z^2+16)) intervalIntegrable_const
    (raw_int hz (1:Polynomial ℝ).continuous)
    (fun t ht => by
      rw [eval_one]
      exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (root_pos hz ht))
        (Real.sqrt_le_sqrt (add_le_add le_rfl (W_bounds ht).2)))
  rw [intervalIntegral.integral_const,smul_eq_mul] at he
  convert he using 1
  ring

theorem origin_basis (i : Idx) : basisMap (periods 0) i = ![2,0,0] i := by
  simp only [basisMap,periods_start,origin,Matrix.cons_val]
  norm_num

theorem Regular.limit (h : Regular K) (i : Idx) (hi : i ≠ 0) :
    Tendsto (ratio K i) atTop (𝓝 0) := by
  have ht (j : Idx) : ContinuousAt (fun x => basisMap (periods x) j) 0 :=
    (basis_rate (fun k => periods_deriv (x := 0)
      (show 0 ∈ spanX by constructor <;> norm_num) k) j).continuousAt
  have hn : basisMap (periods 0) 0 ≠ 0 := by rw [origin_basis]; norm_num
  have h₀ : basisMap (periods 0) i = 0 := by
    rw [origin_basis]
    fin_cases i
    · exact False.elim (hi rfl)
    · rfl
    rfl
  have hh := ((ht i).div (ht 0) hn).tendsto.comp coord_limit
  simp only [Function.comp_def,Pi.div_apply,h₀,zero_div] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
  rw [ratio,h.value hz,h.value hz,mul_div_mul_left _ _ (scale_pos z).ne']
  rfl

theorem Regular.ratio_analytic (h : Regular K) (hy : 0 ≤ y) (i : Idx) :
    AnalyticAt ℝ (ratio K i) y :=
  (h.analytic _ hy i).div (h.analytic _ hy 0) (h.positive hy).ne'

def minor (K : ℝ → Vec) (i : Idx) (y : ℝ) :=
  K y 0*slope K y i - slope K y 0*K y i

theorem ratio_deriv {i : Idx} (ha : ∀ j, AnalyticAt ℝ (fun z => K z j) y) (hn : K y 0 ≠ 0) :
    deriv (ratio K i) y = minor K i y / K y 0 ^2 := by
  have hd := (ha i).differentiableAt.hasDerivAt.div (ha 0).differentiableAt.hasDerivAt hn
  unfold ratio
  rw [show (fun y => K y i / K y 0) = (fun y => K y i) / (fun y => K y 0) by rfl,hd.deriv]
  unfold minor slope
  ring

theorem Regular.ratio_pos (h : Regular K) (hy : 0 ≤ y) : 0 < deriv (ratio K 1) y := by
  rw [ratio_deriv (h.analytic y hy) (h.positive hy).ne']
  exact div_pos (h.strict hy).1 (sq_pos_of_pos (h.positive hy))

end
end SmalePugh.Proof.PF
end

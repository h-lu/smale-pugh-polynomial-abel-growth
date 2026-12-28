module

public import SmalePugh.Proof.KernelRatio
import Mathlib.Tactic.Linarith

/-!
# A regular clock from a finite segment onto the whole time axis
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Kinetics
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Real

def den (t : ℝ) := 1-t^2
def line (t : ℝ) := t / den t
def jac (t : ℝ) := (1+t^2)/(den t)^2
def clock (v : ℝ) := 2*v/(1+√(1+4*v^2))

variable {t : ℝ}

theorem den_pos (ht : t ∈ Ioo (-1:ℝ) 1) : 0 < den t := by
  unfold den
  nlinarith [ht.1,ht.2]

theorem den_nonneg (ht : t ∈ Icc (-1:ℝ) 1) : 0 ≤ den t := by
  unfold den
  nlinarith [ht.1,ht.2]

theorem clock_mem (v : ℝ) : clock v ∈ Ioo (-1:ℝ) 1 := by
  have he : |2*v| < √(1+4*v^2) :=
    (lt_sqrt (abs_nonneg _)).mpr (by rw [sq_abs]; nlinarith)
  rw [mem_Ioo,← abs_lt,clock,abs_div,abs_of_pos (show 0 < 1+√(1+4*v^2) by positivity)]
  exact (div_lt_one (by positivity)).mpr (by linarith)

theorem line_clock (v : ℝ) : line (clock v) = v := by
  have hd := den_pos (clock_mem v)
  rw [line,div_eq_iff hd.ne',den,clock]
  field_simp
  linear_combination -v * sq_sqrt (show 0 ≤ 1+v^2*4 by positivity)

theorem line_deriv (ht : t ∈ Ioo (-1:ℝ) 1) : HasDerivAt line (jac t) t := by
  have hd : HasDerivAt den (-(2*t)) t := by
    simpa using! ((hasDerivAt_id' t).pow 2).const_sub 1
  convert (hasDerivAt_id' t).div hd (den_pos ht).ne' using 1
  · rfl
  unfold jac den
  ring

theorem jac_pos (ht : t ∈ Ioo (-1:ℝ) 1) : 0 < jac t :=
  div_pos (by positivity) (pow_pos (den_pos ht) _)

theorem clock_deriv (v : ℝ) : HasDerivAt clock (jac (clock v))⁻¹ v := by
  apply HasDerivAt.of_local_left_inverse _ (line_deriv (clock_mem v))
    (jac_pos (clock_mem v)).ne' (Eventually.of_forall line_clock)
  unfold clock
  exact (continuousAt_const.mul continuousAt_id).div
    (continuousAt_const.add (by fun_prop)) (by positivity)

theorem clock_top : Tendsto clock atTop (𝓝 1) := by
  apply tendsto_order.mpr
  refine ⟨fun a ha => ?_,fun b hb => Eventually.of_forall fun v => (clock_mem v).2.trans hb⟩
  filter_upwards [eventually_gt_atTop 0,eventually_gt_atTop (1/(1-a))] with v hv he
  have hp : 0 < clock v := by unfold clock; positivity
  have hd : clock v = v*(1-clock v^2) :=
    (div_eq_iff (den_pos (clock_mem v)).ne').mp (line_clock v)
  have hl : 1 < v*(1-a) := (div_lt_iff₀ (by linarith : 0 < 1-a)).mp he
  have hm : v*(1-clock v) ≤ clock v := by
    have := mul_nonneg hv.le (show 0 ≤ clock v - clock v^2 by nlinarith [(clock_mem v).2])
    linarith
  nlinarith [(clock_mem v).2]

theorem clock_bot : Tendsto clock atBot (𝓝 (-1)) := by
  apply (clock_top.comp tendsto_neg_atBot_atTop).neg.congr
  intro v
  simp [clock]
  rw [neg_div,neg_neg]

end
end SmalePugh.Proof.Kinetics
end

module

public import SmalePugh.Proof.ElementaryScaling
import Mathlib.Tactic.Linarith

/-!
# Analytic representatives of the two elementary motions at positive input
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Kinetics
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Real Polynomial Fusion
open scoped ContDiff

variable {j q : ℕ} {first : Bool} {z c d : ℝ} {w : ℝ × ℝ}

def param (first : Bool) (j q : ℕ) (c d : ℝ) (w : ℝ × ℝ) :=
  (speed first q w.2 (c*w.1),depth first j q w.2 (d*w.1))

@[simp] theorem param_base (first : Bool) (j q : ℕ) (c d z : ℝ) :
    param first j q c d (0,z) = (0,0) := by simp [param,speed,depth]

theorem analytic_rpow (hz : 0 < z) (b : ℝ) :
    AnalyticAt ℝ (fun w : ℝ × ℝ => w.2^b) (0,z) :=
  ((contDiffAt_snd (n := ω)).rpow contDiffAt_const hz.ne').analyticAt

theorem analytic_param (hz : 0 < z) (first : Bool) (j q : ℕ) (c d : ℝ) :
    AnalyticAt ℝ (param first j q c d) (0,z) := by
  have hs : AnalyticAt ℝ (fun w : ℝ × ℝ => scaleTime first q w.2) (0,z) := analytic_rpow hz _
  have ha : AnalyticAt ℝ (fun w : ℝ × ℝ => amplitude first w.2) (0,z) := by
    cases first
    · exact (contDiffAt_snd.sqrt hz.ne').analyticAt
    exact analyticAt_snd.inv hz.ne'
  have hp : 0 < z^κ first := rpow_pos_of_pos hz _
  exact (((((analyticAt_const (v := c)).mul analyticAt_fst).mul hs).mul ha).div
    analyticAt_snd hz.ne').prod
    ((((analyticAt_const (v := d)).mul analyticAt_fst).mul (hs.pow _)).div
      (analytic_rpow hz (κ first)) hp.ne')

namespace Response

variable (R : Response first j q)

def model (c d : ℝ) (w : ℝ × ℝ) :=
  let p := param first j q c d w
  w.2 * (1+p.1*finish (R.V p))

theorem model_analytic (hz : 0 < z) (c d : ℝ) :
    AnalyticAt ℝ (R.model c d) (0,z) := by
  have hp := analytic_param hz first j q c d
  have hv : AnalyticAt ℝ R.V (param first j q c d (0,z)) := by rw [param_base]; exact R.analytic
  have hf : AnalyticAt ℝ (fun w => finish (R.V (param first j q c d w))) (0,z) :=
    ((ContinuousMap.evalCLM ℝ (M := ℝ) (Arc.final (-1) 1)).analyticAt _).comp
      ((Arc.J (a := -1) (b := 1) (K := ℝ)).analyticAt _ |>.comp (hv.comp hp))
  exact analyticAt_snd.mul (analyticAt_const.add ((analyticAt_fst.comp hp).mul hf))

theorem model_base (c d z : ℝ) : R.model c d (0,z) = z := by simp [model]

theorem models (hz : 0 < z) (hq : 2 ≤ q) (he : Even q) (hj : Odd j)
    (hl : j < q) (hc : 0 < c) (hd : 0 ≤ d) :
    Models z (fun u => step first (c*u,Q j q (d*u))) (R.model c d) := by
  refine ⟨⟨R.model_analytic hz c d,Eventually.of_forall fun y => R.model_base c d y⟩,?_⟩
  have ht : Tendsto (param first j q c d) (𝓝 (0,z)) (𝓝 (0,0)) :=
    by simpa only [param_base] using (analytic_param hz first j q c d).continuousAt.tendsto
  filter_upwards [ht.eventually R.motion,(continuous_snd.tendsto ((0,z) : ℝ × ℝ)).eventually
    (lt_mem_nhds hz)] with w hw hw' hu
  have hQ : Profile (Q j q (d*w.1)) :=
    (power_profile hq he hj hl le_rfl (mul_nonneg hd hu.le)).1
  exact (step_eq (a := (c*w.1,Q j q (d*w.1))) (mul_pos hc hu) hQ hw'
    (scaled_motion hw' hq hw)).symm

theorem model_difference (hz : 0 < w.2) (hj : Odd j) (c : ℝ) :
    R.model c 0 w - R.model c 1 w =
      w.1^2 * (w.2^(1+exponent first j q) * (c * R.coeff (param first j q c 1 w))) := by
  let p := param first j q c 1 w
  have he : finish (R.V (p.1,0)) - finish (R.V p) = p.2 * R.coeff p := by
    rw [coeff,finish,finish,finish,← ContinuousMap.sub_apply,← map_sub,← R.change_eq,map_smul,
      ContinuousMap.smul_apply,smul_eq_mul]
  have hd : w.2 * p.1 * p.2 = c*w.1*w.1*w.2^(1+exponent first j q) := by
    unfold p param
    rw [one_mul]
    exact speed_depth first hz hj _ _ _
  rw [model,model,show param first j q c 0 w = (p.1,0) by simp [p,param,depth]]
  change w.2*(1+p.1*finish (R.V (p.1,0))) - w.2*(1+p.1*finish (R.V p)) = _
  calc
    _ = w.2 * p.1 * (finish (R.V (p.1,0)) - finish (R.V p)) := by ring
    _ = _ := by rw [he,← mul_assoc,hd]; unfold p; ring

end Response

end
end SmalePugh.Proof.Kinetics
end

module

public import SmalePugh.Proof.KernelCurvature
public import SmalePugh.Proof.RolleLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# Normalized linear combinations and the derivative ratio
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.PF
open SmalePugh.Support
@[expose] public section

open Bern

open Cubic Cubic.Kernels Polynomial


def combo (K : ℝ → Vec) (a : Vec) (y : ℝ) := dot a (K y)
def normalized (K : ℝ → Vec) (a : Vec) (y : ℝ) :=
  a 0 + a 1*ratio K 1 y + a 2*ratio K 2 y
def tilting (K : ℝ → Vec) (a : Vec) (y : ℝ) := a 1 + a 2*bend K y

variable {K : ℝ → Vec} {y : ℝ}

namespace Regular

theorem combo_analytic (h : Regular K) (a : Vec) :
    AnalyticOnNhd ℝ (combo K a) (Ici 0) := fun _ hy =>
  ((analyticAt_const.mul (h.analytic _ hy 0)).add
    (analyticAt_const.mul (h.analytic _ hy 1))).add (analyticAt_const.mul (h.analytic _ hy 2))

theorem norm_analytic (h : Regular K) (a : Vec) :
    AnalyticOnNhd ℝ (normalized K a) (Ici 0) := fun _ hy =>
  (analyticAt_const.add (analyticAt_const.mul (h.ratio_analytic hy 1))).add
    (analyticAt_const.mul (h.ratio_analytic hy 2))

theorem tilt_analytic (h : Regular K) (a : Vec) :
    AnalyticOnNhd ℝ (tilting K a) (Ici 0) := fun _ hy =>
  analyticAt_const.add (analyticAt_const.mul ((h.ratio_analytic hy 2).deriv.div
    (h.ratio_analytic hy 1).deriv (h.ratio_pos hy).ne'))

theorem combo_eq (h : Regular K) (a : Vec) (hy : 0 ≤ y) :
    combo K a y = K y 0 * normalized K a y := by
  have hn := (h.positive hy).ne'
  unfold combo dot normalized ratio
  field_simp

theorem norm_limit (h : Regular K) (a : Vec) :
    Tendsto (normalized K a) atTop (𝓝 (a 0)) := by
  unfold normalized
  simpa only [mul_zero,add_zero] using
    (tendsto_const_nhds (x := a 0)).add ((h.limit 1 (by decide)).const_mul (a 1))
      |>.add ((h.limit 2 (by decide)).const_mul (a 2))

theorem norm_deriv (h : Regular K) (a : Vec) (hy : 0 ≤ y) :
    deriv (normalized K a) y = deriv (ratio K 1) y * tilting K a y := by
  have h₁ := ((h.ratio_analytic hy 1).differentiableAt.hasDerivAt.const_mul (a 1)).const_add (a 0)
  have h₂ := (h.ratio_analytic hy 2).differentiableAt.hasDerivAt.const_mul (a 2)
  have hd := h₁.fun_add h₂
  have hn := (h.ratio_pos hy).ne'
  refine hd.deriv.trans ?_
  unfold tilting bend
  field_simp

theorem tilt_deriv (h : Regular K) (a : Vec) (hy : 0 ≤ y) :
    deriv (tilting K a) y = a 2 * deriv (bend K) y :=
  ((((h.bend_deriv hy).differentiableAt.hasDerivAt).const_mul (a 2)).const_add (a 1)).deriv

theorem combo_mass (h : Regular K) (a : Vec) :
    zeros (combo K a) (Ici 0) = zeros (normalized K a) (Ici 0) := by
  apply zeros_factor (g := fun z => K z 0) (h.norm_analytic a)
    (fun _ hy => h.analytic _ hy 0) (fun _ hy => (h.positive hy).ne')
  intro z hz
  filter_upwards [(h.analytic _ hz 0).continuousAt.eventually_ne (h.positive hz).ne'] with t ht
  change dot a (K t) = K t 0 * normalized K a t
  unfold dot normalized ratio
  field_simp

theorem tilt_mass (h : Regular K) (a : Vec) :
    zeros (deriv (normalized K a)) (Ici 0) = zeros (tilting K a) (Ici 0) := by
  apply zeros_factor (g := deriv (ratio K 1)) (h.tilt_analytic a)
    (fun _ hy => (h.ratio_analytic hy 1).deriv) (fun _ hy => (h.ratio_pos hy).ne')
  intro z hz
  have hn := (h.ratio_pos hz).ne'
  have ha (j : Idx) := (h.ratio_analytic hz j).eventually_analyticAt
  filter_upwards [ha 1,ha 2,(h.ratio_analytic hz 1).deriv.continuousAt.eventually_ne hn]
    with t h₁ h₂ ht
  have hd := (((h₁.differentiableAt.hasDerivAt.const_mul (a 1)).const_add (a 0)).fun_add
    (h₂.differentiableAt.hasDerivAt.const_mul (a 2))).deriv
  refine hd.trans ?_
  rw [Pi.mul_apply,tilting,bend]
  field_simp

end Regular


end
end SmalePugh.Proof.PF
end

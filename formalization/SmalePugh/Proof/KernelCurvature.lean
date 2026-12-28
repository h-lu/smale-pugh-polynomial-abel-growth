module

public import SmalePugh.Proof.NormalKernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# Curvature of the normalized integral curve
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.PF
open SmalePugh.Support
@[expose] public section

open Bern

open Cubic Cubic.Kernels Polynomial


def bend (K : ℝ → Vec) (y : ℝ) :=
  deriv (ratio K 2) y / deriv (ratio K 1) y

variable {K : ℝ → Vec} {y : ℝ}

theorem minor_deriv (ha : ∀ j, AnalyticAt ℝ (fun z => K z j) y) (i : Idx) :
    HasDerivAt (minor K i)
      (K y 0*slope (slope K) y i - slope (slope K) y 0*K y i) y := by
  have hd (j : Idx) : HasDerivAt (fun z => K z j) (slope K y j) y :=
    (ha j).differentiableAt.hasDerivAt
  have he (j : Idx) : HasDerivAt (fun z => slope K z j) (slope (slope K) y j) y :=
    (ha j).deriv.differentiableAt.hasDerivAt
  convert ((hd 0).mul (he i)).sub ((he 0).mul (hd i)) using 1
  · rfl
  ring

theorem Regular.bend_deriv (h : Regular K) (hy : 0 ≤ y) :
    HasDerivAt (bend K) (K y 0 * wrThree K y / wrTwo K y^2) y := by
  have hn := (h.positive hy).ne'
  have h₂ : minor K 1 y ≠ 0 := (h.strict hy).1.ne'
  have he : bend K =ᶠ[𝓝 y] (minor K 2 / minor K 1) := by
    have ha : ∀ᶠ z in 𝓝 y, ∀ i, AnalyticAt ℝ (fun t => K t i) z :=
      eventually_all.mpr (fun i => (h.analytic _ hy i).eventually_analyticAt)
    filter_upwards [ha,(h.analytic _ hy 0).continuousAt.eventually_ne hn] with z hz hz'
    rw [bend,ratio_deriv hz hz',ratio_deriv hz hz',div_div_div_cancel_right₀ (pow_ne_zero _ hz')]
    rfl
  have hd (i : Idx) := minor_deriv (h.analytic _ hy) i
  convert ((hd 2).div (hd 1) h₂).congr_of_eventuallyEq he using 1
  simp only [minor,wrTwo,wrThree,det,cross]; ring

theorem Regular.bend_neg (h : Regular K) (hy : 0 ≤ y) : deriv (bend K) y < 0 := by
  rw [(h.bend_deriv hy).deriv]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (h.positive hy) (h.strict hy).2)
    (sq_pos_of_pos (h.strict hy).1)

def flip (K : Triple) (y : ℝ) (i : Idx) := K i y

theorem wr_two (K : Triple) (y : ℝ) : wr K 2 y = wrTwo (flip K) y := by
  simp [wr,wrTwo,Matrix.det_fin_two,cross,flip,slope,iteratedDeriv_one]
  ring

theorem wr_three (K : Triple) (y : ℝ) : wr K 3 y = wrThree (flip K) y := by
  simp [wr,wrThree,Matrix.det_fin_three,det,cross,flip,slope,iteratedDeriv_succ]
  ring

theorem regular_of_continues {L : Triple} (h : Continues basis L) : Regular (flip L) :=
  ⟨fun y hy i => (h i).1 y hy, fun _ hy i => (h i).2 hy.le⟩

theorem curvature : Curvature := by
  intro L h
  have hk := regular_of_continues h
  refine ⟨hk.limit 1 (by decide),hk.limit 2 (by decide),?_⟩
  intro y hy
  rw [wr_two,wr_three]
  exact ⟨hk.ratio_pos hy,ratio_deriv (hk.analytic y hy) (hk.positive hy).ne',
    (hk.bend_deriv hy).deriv,hk.bend_neg hy⟩


end
end SmalePugh.Proof.PF
end

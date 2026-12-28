module

public import SmalePugh.Proof.MatchCenter
import Mathlib.Tactic.Linarith

/-!
# Analytic removal of the automatic critical point
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Match
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open scoped unitInterval ContDiff
open Polynomial


theorem analytic_param_deriv {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f : P → ℝ → ℝ} {x : P × ℝ} (h : AnalyticAt ℝ (Function.uncurry f) x) :
    AnalyticAt ℝ (Function.uncurry (fun p => deriv (f p))) x := by
  let d (z : P × ℝ) := fderiv ℝ (Function.uncurry f) z (0,1)
  have hd : AnalyticAt ℝ d x :=
    ((ContinuousLinearMap.apply ℝ ℝ ((0:P),(1:ℝ))).analyticAt _).comp h.fderiv
  apply hd.congr
  filter_upwards [h.eventually_analyticAt] with ⟨p,y⟩ hy
  have hv := hy.differentiableAt.hasFDerivAt.comp y (hasFDerivAt_prodMk_right p y)
  have ht := hy.curry_right.differentiableAt.hasDerivAt.hasFDerivAt
  simpa [d,Function.uncurry] using DFunLike.congr_fun (hv.unique ht) 1

theorem analytic_param_nth {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f : P → ℝ → ℝ} {x : P × ℝ} (h : AnalyticAt ℝ (Function.uncurry f) x) (n : ℕ) :
    AnalyticAt ℝ (Function.uncurry (fun p => iteratedDeriv n (f p))) x := by
  induction n with
  | zero => simpa
  | succ n ih => simpa only [iteratedDeriv_succ] using analytic_param_deriv ih

namespace Shots

variable {k y : ℝ} (S : Shots k)

theorem flat_nonzero (v : Dir) :
    ∀ᶠ p in 𝓝 (pin v), p.2 ≠ 0 → deriv (S.divided p) 0 = 0 := by
  have ht : Tendsto coords (𝓝 (pin v)) (𝓝 base) := by
    simpa using coords_smooth.continuous.tendsto (pin v)
  have hj : Tendsto (fun p => (p,(0:ℝ))) (𝓝 (pin v)) (𝓝 (pin v,0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [ht.eventually S.flat,hj.eventually
    (S.divided_eq v le_rfl).eventually_nhds] with p hp he hn
  have hd := (hp.const_mul k).div_const p.2
  have h : HasDerivAt (S.divided p) (k*0/p.2) 0 := by
    apply hd.congr_of_eventuallyEq
    filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually he] with t ht
    exact (eq_div_iff hn).mpr ((mul_comm _ _).trans ht)
  simpa using h.deriv

theorem flat_divided (v : Dir) :
    ∀ᶠ p in 𝓝 (pin v), deriv (S.divided p) 0 = 0 := by
  have hd : AnalyticAt ℝ (fun p => deriv (S.divided p) 0) (pin v) :=
    (analytic_param_deriv (S.divided_analytic v le_rfl)).curry_left
  filter_upwards [hd.eventually_analyticAt,(S.flat_nonzero v).eventually_nhds]
    with ⟨a,d⟩ ha he
  by_cases h : d = 0
  · subst d
    have ht : Tendsto (fun t => (a,t)) (𝓝[≠] (0:ℝ)) (𝓝 (a,0)) :=
      tendsto_const_nhds.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)
    exact tendsto_nhds_unique_of_eventuallyEq (ha.continuousAt.tendsto.comp ht)
      tendsto_const_nhds (by
        filter_upwards [self_mem_nhdsWithin,ht.eventually he] with t ht h using h ht)
  exact he.self_of_nhds h

def reduced (p : Point) (y : ℝ) :=
  Secant.diff (Function.uncurry (fun t => deriv (S.divided t))) (p,y)

theorem reduced_analytic (v : Dir) (hy : 0 ≤ y) :
    AnalyticAt ℝ (Function.uncurry S.reduced) (pin v,y) :=
  Secant.analytic_diff (analytic_param_deriv (S.divided_analytic v hy))
    (analytic_param_deriv (S.divided_analytic v le_rfl))

theorem reduced_eq {p : Point} (h : deriv (S.divided p) 0 = 0) (y : ℝ) :
    deriv (S.divided p) y = y * S.reduced p y := by
  have he := Secant.diff_spec (Function.uncurry (fun t => deriv (S.divided t))) (p,y)
  simpa only [reduced,Function.uncurry,smul_eq_mul,h,sub_zero] using he.symm

end Shots

end
end SmalePugh.Proof.Match
end

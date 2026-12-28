module

public import SmalePugh.Proof.RemoveRoot
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Tactic.Linarith

/-!
# The argument principle on a disc by successive analytic division
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section


open Metric
variable {f g : ℂ → ℂ} {c w : ℂ} {R : ℝ}

theorem finite_circle (hR : 0 ≤ R) (hf : AnalyticOnNhd ℂ f (closedBall c R))
    (hn : ∀ z ∈ sphere c R, f z ≠ 0) : zeros f (closedBall c R) < ⊤ :=
  zeros_finite_of_nonzero (isCompact_closedBall _ _) (convex_closedBall _ _).isPreconnected
    hf (sphere_subset_closedBall (circleMap_mem_sphere c hR 0)) (hn _ (circleMap_mem_sphere c hR 0))

theorem analytic_logDeriv (hf : AnalyticAt ℂ f w) (hn : f w ≠ 0) :
    AnalyticAt ℂ (logDeriv f) w := hf.deriv.div hf hn

theorem integrable_logDeriv (hR : 0 ≤ R) (hf : AnalyticOnNhd ℂ f (closedBall c R))
    (hn : ∀ z ∈ sphere c R, f z ≠ 0) : CircleIntegrable (logDeriv f) c R :=
  ContinuousOn.circleIntegrable hR fun z hz =>
    (analytic_logDeriv (hf z (sphere_subset_closedBall hz)) (hn z hz)).continuousAt.continuousWithinAt

theorem logDeriv_peel (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hw : w ∈ closedBall c R)
    (hn : ∀ z ∈ sphere c R, f z ≠ 0) (hr : f w = 0) :
    (∮ z in C(c,R), logDeriv f z) =
      2 * (Real.pi : ℂ) * Complex.I + ∮ z in C(c,R), logDeriv (dslope f w) z := by
  have hb : w ∈ ball c R := (mem_closedBall.mp hw).lt_of_ne fun e => hn w e hr
  have hR := (dist_nonneg (x := w) (y := c)).trans (mem_closedBall.mp hw)
  have hs (z : ℂ) (hz : z ∈ sphere c R) : z - w ≠ 0 ∧ dslope f w z ≠ 0 := by
    have h := hn z hz
    rw [root_factor hr,Pi.mul_apply] at h
    exact (mul_ne_zero_iff.mp h)
  have hg := analytic_dslope w hf
  have he : EqOn (logDeriv f) (fun z => (z-w)⁻¹ + logDeriv (dslope f w) z) (sphere c R) := by
    intro z hz
    have h₁ : HasDerivAt (fun t => t-w) 1 z := (hasDerivAt_id' _).sub_const _
    have h₂ := (hg z (sphere_subset_closedBall hz)).differentiableAt
    calc
      _ = logDeriv ((fun t => t-w) * dslope f w) z :=
        congrArg (logDeriv · z) (root_factor hr)
      _ = _ := by
        rw [logDeriv_mul z (hs z hz).1 (hs z hz).2 h₁.differentiableAt h₂]
        simp only [logDeriv,Pi.div_apply,h₁.deriv,one_div]
  have hi : CircleIntegrable (fun z => (z-w)⁻¹) c R :=
    ContinuousOn.circleIntegrable hR ((continuous_id'.continuousOn.sub continuousOn_const).inv₀
      (fun z hz => (hs z hz).1))
  rw [circleIntegral.integral_congr hR he, circleIntegral.integral_add hi
    (integrable_logDeriv hR hg (fun z hz => (hs z hz).2)),circleIntegral.integral_sub_inv_of_mem_ball hb]

theorem argument_disc {n : ℕ} (hR : 0 < R) (hf : AnalyticOnNhd ℂ f (closedBall c R))
    (hn : ∀ z ∈ sphere c R, f z ≠ 0) (he : zeros f (closedBall c R) = n) :
    (∮ z in C(c,R), logDeriv f z) = n * (2 * (Real.pi : ℂ) * Complex.I) := by
  induction n generalizing f with
  | zero =>
    have h₀ (z : ℂ) (hz : z ∈ closedBall c R) : f z ≠ 0 :=
      (hf z hz).analyticOrderAt_eq_zero.mp
        (le_zero_iff.mp ((order_le_zeros _ hz).trans (by simpa using he.le)))
    have hd : DifferentiableOn ℂ (logDeriv f) (closure (ball c R)) := by
      rw [closure_ball _ hR.ne']
      exact fun z hz => (analytic_logDeriv (hf z hz) (h₀ z hz)).differentiableAt.differentiableWithinAt
    rw [Nat.cast_zero,zero_mul,hd.diffContOnCl.circleIntegral_eq_zero hR.le]
  | succ n ih =>
    obtain ⟨w,hw,hr⟩ : ∃ w ∈ closedBall c R, f w = 0 := by
      by_contra! h
      rw [zeros_eq_zero h] at he
      exact (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)) he.symm
    have hn' (z : ℂ) (hz : z ∈ sphere c R) : dslope f w z ≠ 0 := by
      have h := hn z hz
      rw [root_factor hr,Pi.mul_apply] at h
      exact (mul_ne_zero_iff.mp h).2
    have he' : zeros (dslope f w) (closedBall c R) = n := by
      rw [zeros_dslope hf hw hr,Nat.cast_succ,add_comm (n:ℕ∞)] at he
      exact WithTop.add_left_cancel (show (1:ℕ∞) ≠ ⊤ from ENat.one_ne_top) he
    rw [logDeriv_peel hf hw hn hr,ih (analytic_dslope w hf) hn' he',Nat.cast_succ]
    ring

end
end SmalePugh.Proof
end

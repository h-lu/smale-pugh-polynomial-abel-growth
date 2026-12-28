module

public import SmalePugh.Proof.RadicalTrajectory
import Mathlib.Tactic.Linarith

/-!
# The two signed Abel variations on the full interval
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Variation
open SmalePugh.Support
@[expose] public section

open Polynomial Moments Arc


variable {a u r v : ℝ} {q : Pair}

theorem sign_transfer (ha : a ≤ 1) (he : ends a q.1) (hu : allowed a q u)
    (hr : r^2 = u) (hn : r ≠ 0) (hv : 0 < v * radical a q u) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), r ∈ domain (perturb q ε) a ∧
      0 < v * (ret (perturb q ε) a r - r) := by
  let A := coeffAt a q.1.derivative
  let b := coeffAt a q.2
  let B := fun ε : ℝ => ε • b
  have hA : AnalyticAt ℝ (fun _ : ℝ => A) 0 := analyticAt_const
  have hB : AnalyticAt ℝ B 0 := analyticAt_id.smul analyticAt_const
  have hR : AnalyticAt ℝ (fun _ : ℝ => r) 0 := analyticAt_const
  have hx := ivp_of_solves (reference_solves ha he hu hr)
  change IVP A (coeffAt a (C 0*q.2)) r _ at hx
  rw [scaled_coeff] at hx
  obtain ⟨x,hx',_,ht⟩ := analytic_ivp hA hB hR hx
  let G := fun ε => Arc.J (b*factor A (B ε) (x ε)) (final a 1)
  have hg : AnalyticAt ℝ G 0 := by
    have hf := analytic_E (((Arc.J.analyticAt _).comp
      ((hA.mul (hx'.pow 2)).add (hB.mul hx'))).neg)
    exact ((ContinuousMap.evalCLM ℝ (M := ℝ) (final a 1)).analyticAt _).comp
      ((Arc.J.analyticAt _).comp ((analyticAt_const (v := b)).mul hf))
  have hv' : 0 < v * G 0 := by
    rw [show G 0 = _ from factor_radical ha he hu hr hn ht.self_of_nhds]
    exact hv
  have hgood : ∀ᶠ ε in 𝓝 (0:ℝ), 0 < v * G ε :=
    (continuousAt_const.mul hg.continuousAt).eventually (lt_mem_nhds hv')
  filter_upwards [eventually_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds ht,
    eventually_nhdsWithin_of_eventually_nhds hgood] with ε hε h₁ h₂
  have hs : IVP (coeffAt a (perturb q ε).1) (coeffAt a (perturb q ε).2) r (x ε) := by
    change IVP A (coeffAt a (C ε*q.2)) r (x ε)
    rwa [scaled_coeff]
  refine ⟨⟨_,(ivp_iff_solves _).mp hs⟩,?_⟩
  rw [← hs.ret_eq]
  apply endpoint_sign h₁ hn (zero_integral _ he)
  change 0 < v * Arc.J ((ε • b) * factor A (B ε) (x ε)) (final a 1)
  rw [smul_mul_assoc,map_smul,ContinuousMap.smul_apply,smul_eq_mul,mul_left_comm]
  exact mul_pos hε h₂

end
end SmalePugh.Proof.Variation
end

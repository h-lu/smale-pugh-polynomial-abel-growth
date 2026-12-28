module

public import SmalePugh.Proof.HolomorphicFamily
import Mathlib.Tactic.Linarith

/-!
# Uniform convergence on compact sets and extension in the state variable
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section


open Metric
variable {P : Type} [TopologicalSpace P] {f : P → ℂ → ℂ} {p : P}
    {S : Set ℂ} {z : ℂ}

theorem uniform_on_compact (hS : IsCompact S)
    (hc : ∀ w ∈ S, ContinuousAt (Function.uncurry f) (p,w)) :
    TendstoUniformlyOn f (f p) (𝓝 p) S := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  apply compact_uniform hS
  intro w hw
  have hk : ContinuousAt (fun y : P × ℂ => f p y.2) (p,w) :=
    (hc w hw).comp (x := (p,w)) (g := Function.uncurry f) (f := fun y : P × ℂ => (p,y.2)) (continuousAt_const.prodMk continuousAt_snd)
  exact (hk.dist (hc w hw)).eventually (gt_mem_nhds (by simpa [Function.uncurry]))

theorem analytic_limit {f : ℝ → ℂ → ℂ} (s : ℝ)
    (hc : ∀ᶠ y in 𝓝 (s,z), ContinuousAt (Function.uncurry f) y ∧
      (y.1 ≠ 0 → AnalyticAt ℂ (f y.1) y.2)) : AnalyticAt ℂ (f s) z := by
  obtain ⟨U,hU,V,hV,h⟩ := mem_nhds_prod_iff.mp hc
  obtain ⟨r,hr,hV'⟩ := nhds_basis_closedBall.mem_iff.mp hV
  have h₁ := uniform_on_compact (f := f) (p := s) (isCompact_closedBall z r)
    (fun w hw => (h (show (s,w) ∈ U ×ˢ V from ⟨mem_of_mem_nhds hU,hV' hw⟩)).1)
  by_cases hs : s = 0
  · subst s
    have hd : ∀ᶠ t in 𝓝[≠] (0:ℝ), DifferentiableOn ℂ (f t) (ball z r) := by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hU] with t ht ht' w hw
      have ha := h (show (t,w) ∈ U ×ˢ V from ⟨ht',hV' (ball_subset_closedBall hw)⟩)
      exact (ha.2 ht).differentiableAt.differentiableWithinAt
    have hu : TendstoUniformlyOn f (f 0) (𝓝[≠] (0:ℝ)) (ball z r) :=
      fun u hu => (h₁.mono ball_subset_closedBall u hu).filter_mono nhdsWithin_le_nhds
    exact (hu.tendstoLocallyUniformlyOn.differentiableOn hd isOpen_ball).analyticAt
      (ball_mem_nhds _ hr)
  exact hc.self_of_nhds.2 hs

theorem limitOn_of_continuity {r : ℝ} (hr : 0 < r)
    (hf : ∀ w ∈ disc r, ∀ᶠ y in 𝓝 (p,w), ContinuousAt (Function.uncurry f) y ∧
      AnalyticAt ℂ (f y.1) y.2)
    {u : ℕ → P} (hu : Tendsto u atTop (𝓝 p)) : LimitOn r (fun i => f (u i)) (f p) := by
  have hS : IsCompact (disc r) := isCompact_closedBall _ _
  refine ⟨hr,fun w hw => (hf w hw).self_of_nhds.2,?_,?_⟩
  · refine hu.eventually (p := fun x => AnalyticOnNhd ℂ (f x) (disc r)) ?_
    exact compact_uniform hS (P := fun x w => AnalyticAt ℂ (f x) w)
      (fun w hw => (hf w hw).mono fun _ h => h.2)
  intro ε hε
  refine hu.eventually (p := fun x => ∀ z ∈ disc r, ‖f x z - f p z‖ < ε) ?_
  have hk := uniform_on_compact (p := p) (f := f) hS
    (fun w hw => (hf w hw).self_of_nhds.1)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hk ε hε] with x hx w hw
  rw [← dist_eq_norm,dist_comm]
  exact hx w hw

theorem family_limit {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {f : Q → ℂ → ℂ} {q : Q} (hf : HolomorphicFamily f q 0)
    {u : ℕ → Q} (hu : Tendsto u atTop (𝓝 q)) :
    ∃ r : ℝ, 0 < r ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ r → LimitOn ρ (fun i => f (u i)) (f q) := by
  obtain ⟨U,hU,V,hV,h⟩ := mem_nhds_prod_iff.mp hf.near
  obtain ⟨r,hr,hV'⟩ := nhds_basis_closedBall.mem_iff.mp hV
  refine ⟨r,hr,fun ρ hρ hρ' => limitOn_of_continuity hρ ?_ hu⟩
  intro w hw
  have ha : HolomorphicFamily f q w := h (show (q,w) ∈ U ×ˢ V from
    ⟨mem_of_mem_nhds hU,hV' (closedBall_subset_closedBall hρ' hw)⟩)
  exact ha.near.mono fun _ hi => ⟨hi.joint.continuousAt,hi.slice⟩

end
end SmalePugh.Proof
end

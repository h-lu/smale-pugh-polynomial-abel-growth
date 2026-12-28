module

public import SmalePugh.Proof.InteriorJet
import Mathlib.Tactic.Linarith

/-!
# Stability of the inner count over the full parameter space
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Match
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open scoped unitInterval ContDiff
open Polynomial


open Metric

theorem family_zeros {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f : P → ℂ → ℂ} {p : P} (ha : HolomorphicFamily f p 0)
    (hn : analyticOrderAt (f p) 0 ≠ ⊤) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ᶠ q in 𝓝 p, zeros (f q) (disc r) = analyticOrderAt (f p) 0 := by
  obtain ⟨ρ,hρ,h⟩ := family_radius ha.near
  filter_upwards [isolated_radius ha.slice hn,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds hρ)] with r hr hr'
  have hs : disc r ⊆ disc ρ := closedBall_subset_closedBall (le_of_lt hr')
  have h₀ := mem_ball_self (x := p) hρ
  have ha' : ∀ᶠ q in 𝓝 p, AnalyticOnNhd ℂ (f q) (disc r) := by
    filter_upwards [ball_mem_nhds p hρ] with q hq z hz using (h q hq z (hs hz)).slice
  have hu : TendstoUniformlyOn f (f p) (𝓝 p) (sphere (0:ℂ) r) :=
    uniform_on_compact (isCompact_sphere _ _) (fun z hz =>
      (h p h₀ z (hs (sphere_subset_closedBall hz))).joint.continuousAt)
  have he := stable_circle hr.1 ha'.self_of_nhds hr.2.2 ha' (fun ε hε => by
    simpa only [dist_eq_norm,norm_sub_rev] using Metric.tendstoUniformlyOn_iff.mp hu ε hε)
  exact he.mono fun _ hq => hq.1.trans hr.2.1

theorem interior_circle {v : Dir} (hv : innerOrder v ≠ ⊤) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ᶠ p in 𝓝 (pin v), p.2 ≠ 0 →
      Extension (pair (coords p)) r ∧ zeros (DC (pair (coords p))) (disc r) = innerOrder v := by
  obtain ⟨s,hs,hr⟩ := uniform_shots (‖base‖+1)
  have hb : ∀ᶠ p in 𝓝 (pin v), ShotDisc (pair (coords p)) s := by
    have h : ‖coords (pin v)‖ < ‖base‖+1 := by simp
    filter_upwards [coords_smooth.continuous.continuousAt.norm.eventually (gt_mem_nhds h)]
      with p hp
    exact hr _ (degree_pair _) (by rw [vec_pair]; exact hp.le)
  obtain ⟨ρ,hρ,h⟩ := family_radius
    ((inside_family (pin v)).near.and (inside_eq v).eventually_nhds)
  filter_upwards [family_zeros (inside_family _) hv,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (lt_min hs hρ))] with r he hl
  obtain ⟨hl₁,hl₂⟩ := lt_min_iff.mp hl
  filter_upwards [hb,he,ball_mem_nhds (pin v) hρ] with p hp he' hρ' hd
  have hu := hp.mono hl₁.le
  refine ⟨hu.1,hu.mass_eq.symm.trans (Eq.trans ?_ he')⟩
  apply zeros_congr
  intro z hz
  obtain ⟨ha,hi⟩ := h p hρ' z (closedBall_subset_closedBall hl₂.le hz)
  have hfun : Cubic.I (pair (coords p)) =ᶠ[𝓝 z] (fun w => (p.2:ℂ)*inside p w) :=
    ((tendsto_const_nhds (x := p)).prodMk_nhds tendsto_id).eventually hi
  exact (analyticOrderAt_congr hfun).trans (constant_factor (Complex.ofReal_ne_zero.mpr hd) ha.slice)

end
end SmalePugh.Proof.Match
end

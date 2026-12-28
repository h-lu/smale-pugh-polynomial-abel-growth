module

public import SmalePugh.Proof.Rouche
import Mathlib.Tactic.Linarith

/-!
# Stability on fixed closed discs and isolation of the limiting germ
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section


open Metric
variable {ι : Type} {l : Filter ι} {f : ι → ℂ → ℂ} {g : ℂ → ℂ} {c : ℂ} {R ρ : ℝ}

theorem stable_circle (hρ : 0 < ρ) (hg : AnalyticOnNhd ℂ g (closedBall c ρ))
    (hz : ∀ z ∈ sphere c ρ, g z ≠ 0)
    (hf : ∀ᶠ i in l, AnalyticOnNhd ℂ (f i) (closedBall c ρ))
    (hlim : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ z ∈ sphere c ρ, ‖f i z - g z‖ < ε) :
    ∀ᶠ i in l, zeros (f i) (closedBall c ρ) = zeros g (closedBall c ρ) ∧
      ∀ z ∈ sphere c ρ, f i z ≠ 0 := by
  obtain ⟨w,hw,hm⟩ := (isCompact_sphere c ρ).exists_isMinOn
    ⟨_,circleMap_mem_sphere c hρ.le 0⟩ (hg.continuousOn.mono sphere_subset_closedBall).norm
  filter_upwards [hf,hlim _ (norm_pos_iff.mpr (hz w hw))] with i hi h
  have he (z : ℂ) (ht : z ∈ sphere c ρ) : ‖f i z - g z‖ < ‖g z‖ := (h z ht).trans_le (hm ht)
  exact ⟨(rouche g (f i) c ρ hρ hg hi he).1,fun z ht => (boundary_ratio (he z ht)).2.1⟩

theorem isolated_radius (hg : AnalyticAt ℂ g c) (ho : analyticOrderAt g c ≠ ⊤) :
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), 0 < ρ ∧ zeros g (closedBall c ρ) = analyticOrderAt g c ∧
      ∀ z ∈ sphere c ρ, g z ≠ 0 := by
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (punctured_nonzero hg ho))
  filter_upwards [self_mem_nhdsWithin, eventually_lt_nhds hδ |>.filter_mono nhdsWithin_le_nhds]
    with ρ hρ hρ'
  have hr : 0 < ρ := hρ
  refine ⟨hr,?_,fun z hz => h (lt_of_eq_of_lt (mem_sphere.mp hz) hρ') ?_⟩
  · rw [zeros_on (singleton_subset_iff.mpr (mem_closedBall_self hr.le)),zeros_single]
    intro z hz he
    exact by_contra fun hn => h ((mem_closedBall.mp hz).trans_lt hρ') hn he
  · exact dist_pos.mp (hr.trans_eq (mem_sphere.mp hz).symm)

theorem stableOrder : StableOrder := by
  intro R f g hl ho
  obtain ⟨hR,hg,hf,hl⟩ := hl
  have ha := hg 0 (mem_closedBall_self hR.le)
  filter_upwards [isolated_radius ha ho.ne,eventually_lt_nhds hR |>.filter_mono nhdsWithin_le_nhds]
    with ρ hρ hρ'
  have hs := closedBall_subset_closedBall (x := (0:ℂ)) hρ'.le
  refine ⟨hρ',?_⟩
  rw [← hρ.2.1]
  exact stable_circle hρ.1 (fun z hz => hg z (hs hz)) hρ.2.2
    (hf.mono fun _ h z hz => h z (hs hz))
    (fun ε hε => (hl ε hε).mono fun _ h z hz => h z (hs (sphere_subset_closedBall hz)))

end
end SmalePugh.Proof
end

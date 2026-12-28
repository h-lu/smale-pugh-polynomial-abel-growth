module

public import SmalePugh.Support.Matching
public import SmalePugh.Proof.CubeZero
public import SmalePugh.Proof.RegularBand
import Mathlib.Tactic.Linarith

/-!
# Selection of exact zeros under uniform convergence of residuals
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Cube
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Metric

variable {ι α : Type} [Fintype ι] {l : Filter α} {p : Vec ι} {r : ℝ}
    {R : α → Vec ι → Vec ι}

theorem select_zero (hr : 0 < r) (hc : ∀ᶠ i in l, ContinuousOn (R i) (closedBall p r))
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ x ∈ closedBall p r, ‖R i x - (x-p)‖ < ε) :
    ∃ y : α → Vec ι, Tendsto y l (𝓝 p) ∧
      ∀ᶠ i in l, y i ∈ closedBall p r ∧ R i (y i) = 0 := by
  classical
  have hh : ∀ᶠ i in l, ∃ x ∈ closedBall p r, R i x = 0 :=
    (hc.and (he r hr)).mono fun _ h => zero hr h.1 h.2
  let y (i : α) := if h : ∃ x ∈ closedBall p r, R i x = 0 then h.choose else p
  have hy : ∀ᶠ i in l, y i ∈ closedBall p r ∧ R i (y i) = 0 :=
    hh.mono fun i hi => by dsimp only [y]; rw [dite_eq_left hi]; exact hi.choose_spec
  refine ⟨y,Metric.tendsto_nhds.mpr ?_,hy⟩
  intro ε hε
  filter_upwards [hy,he ε hε] with i hi he'
  simpa only [hi.2,zero_sub,norm_neg,dist_eq_norm] using he' _ hi.1

theorem local_zero (hc : ∀ᶠ z : α × Vec ι in l ×ˢ 𝓝 p, ContinuousAt (R z.1) z.2)
    (he : ∀ᶠ x in 𝓝 p, Tendsto (Function.uncurry R) (l ×ˢ 𝓝 x) (𝓝 (x-p))) :
    ∃ y : α → Vec ι, Tendsto y l (𝓝 p) ∧ ∀ᶠ i in l, R i (y i) = 0 := by
  obtain ⟨a,ha,b,hb,h⟩ := eventually_prod_iff.mp hc
  obtain ⟨r,hr,hu⟩ := Metric.mem_nhds_iff.mp (hb.and he)
  have hv := (closedBall_subset_ball (half_lt_self hr)).trans hu
  have hw : ∀ᶠ i in l, ContinuousOn (R i) (closedBall p (r/2)) :=
    ha.mono fun _ hi _ hx => (h hi (hv hx).1).continuousWithinAt
  have hh : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ x ∈ closedBall p (r/2), ‖R i x - (x-p)‖ < ε := by
    intro ε hε
    apply filter_uniform (isCompact_closedBall _ _)
    intro x hx
    have hl : Tendsto (fun z : α × Vec ι => z.2 - p) (l ×ˢ 𝓝 x) (𝓝 (x-p)) :=
      tendsto_snd.sub_const _
    have ht := (((hv hx).2).sub hl).norm
    rw [sub_self,norm_zero] at ht
    exact ht.eventually (gt_mem_nhds hε)
  obtain ⟨y,hy,hy'⟩ := select_zero (half_pos hr) hw hh
  exact ⟨y,hy,hy'.mono fun _ h => h.2⟩

theorem affine_step (D : Vec ι ≃L[ℝ] Vec ι) (hr : 0 < r)
    (hc : ∀ᶠ i in l, ContinuousOn (R i) (closedBall p r))
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ x ∈ closedBall p r, ‖R i x - D (x-p)‖ < ε) :
    (∀ᶠ i in l, MapsTo (fun x => x-D.symm (R i x)) (closedBall p r) (closedBall p r)) ∧
    ∃ y : α → Vec ι, Tendsto y l (𝓝 p) ∧
      ∀ᶠ i in l, y i ∈ closedBall p r ∧ R i (y i) = 0 := by
  let F := fun i x => D.symm (R i x)
  have hh : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ x ∈ closedBall p r, ‖F i x - (x-p)‖ < ε := by
    intro ε hε
    have ht := D.symm.continuous.continuousAt (x := 0)
    obtain ⟨δ,hδ,hu⟩ := Metric.continuousAt_iff.mp ht ε hε
    filter_upwards [he δ hδ] with i hi x hx
    simpa only [map_zero,dist_zero_right,map_sub,D.symm_apply_apply,F] using
      hu (x := R i x - D (x-p)) (by rw [dist_zero_right]; exact hi _ hx)
  refine ⟨?_,?_⟩
  · filter_upwards [hh r hr] with i hi x hx
    rw [mem_closedBall,dist_eq_norm,show x-D.symm (R i x)-p = -(F i x - (x-p)) by
      unfold F; abel,norm_neg]
    exact (hi _ hx).le
  obtain ⟨y,hy,hy'⟩ := select_zero hr (hc.mono fun _ hi => D.symm.continuous.comp_continuousOn hi) hh
  exact ⟨y,hy,hy'.mono fun _ h => ⟨h.1,D.symm.injective (h.2.trans (map_zero _).symm)⟩⟩

theorem brouwer_step : Negative.BrouwerStep := by
  intro k p r D R hr _ hc he
  exact affine_step (R := R) (p := p) D hr hc he

end
end SmalePugh.Proof.Cube
end

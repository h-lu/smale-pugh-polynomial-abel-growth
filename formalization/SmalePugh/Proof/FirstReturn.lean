module

public import SmalePugh.Proof.FlightChart

/-!
# Analyticity and the sign of the derivative of the first return

The reversed flight supplies a local analytic inverse. Consequently the
derivative cannot vanish. To establish its sign on a whole closed interval
it suffices to compare the two endpoint values.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof
open Support Support.Planar Support.Flow
@[expose] public section

def RegularSection (S : Set Plane) (H : Plane → ℝ) : Prop :=
  InjOn H S ∧ ∃ a : ℝ, ∃ J : Set ℝ, IsOpen J ∧ S = {a} ×ˢ J ∧
    ∀ y ∈ J, AnalyticAt ℝ (fun t => H (a,t)) y ∧ deriv (fun t => H (a,t)) y ≠ 0

variable {S : Set Plane} {H : Plane → ℝ} {f g : BiPoly} {σ : ℝ} {u v : Plane}

theorem RegularSection.vertical (h : RegularSection S H) : Vertical S H := by
  obtain ⟨hi,a,J,ho,rfl,ha⟩ := h
  refine ⟨⟨a,J,ho,rfl⟩,hi,?_⟩
  have hc : ContinuousOn (fun t => H (a,t)) J := fun y hy =>
    (ha y hy).1.continuousAt.continuousWithinAt
  apply (hc.comp (f := Prod.snd) (s := {a} ×ˢ J) continuous_snd.continuousOn (fun _ hx => hx.2)).congr
  rintro ⟨x,y⟩ ⟨(hx : x = a),_⟩
  subst x
  rfl

theorem shot_chart (hS : RegularSection S H) (hσ : σ ≠ 0) (h : Passage f g σ S u v) :
    AnalyticAt ℝ (shot f g σ S H) (H u) ∧
    ∀ᶠ s in 𝓝 (H u), shot f g (-σ) S H (shot f g σ S H s) = s := by
  obtain ⟨hi,a,J,hJ,rfl,ha⟩ := hS
  obtain ⟨b,y⟩ := u
  have hb : b = a := h.1.1
  subst b
  let F := fun t => H (a,t)
  obtain ⟨hf,hd⟩ := ha y h.1.2
  let Y := hf.hasStrictDerivAt.localInverse F _ y hd
  have hy : AnalyticAt ℝ Y (F y) := hf.analyticAt_localInverse hd
  have hi' : Y (F y) = y := (hf.hasStrictDerivAt.eventually_left_inverse hd).self_of_nhds
  have he : ∀ᶠ s in 𝓝 (F y), F (Y s) = s := hf.hasStrictDerivAt.eventually_right_inverse hd
  let U : ℝ → Plane := fun s => (a,Y s)
  have hu : AnalyticAt ℝ U (F y) := analyticAt_const.prod hy
  have hm : ∀ᶠ s in 𝓝 (F y), U s ∈ {a} ×ˢ J :=
    (hy.continuousAt.eventually (hJ.eventually_mem (by rw [hi']; exact h.1.2))).mono
      fun s hs => ⟨rfl,hs⟩
  have hu' : U (F y) = (a,y) := Prod.ext rfl hi'
  obtain ⟨Z,hz,hv,hh⟩ := flight_chart hJ hσ (hu'.symm ▸ h) hu hm
  constructor
  · have hav : AnalyticAt ℝ F (Z (F y)).2 := by rw [hv]; exact (ha v.2 h.2.1.2).1
    have hza : AnalyticAt ℝ (fun s => (Z s).2) (F y) := analyticAt_snd.comp hz
    apply (hav.comp (f := fun s => (Z s).2) hza).congr
    filter_upwards [he,hh] with s hs hf'
    have het : H (U s) = s := hs
    have e := shot_eq hi hf'
    rw [het,show Z s = (a,(Z s).2) from Prod.ext hf'.2.1.1 rfl] at e
    exact e.symm
  · filter_upwards [he,hh] with s hs hf'
    have e := shot_back hi hf'
    rwa [show H (U s) = s from hs] at e

theorem shot_regular (hS : RegularSection S H) (hσ : σ ≠ 0) (h : Passage f g σ S u v) :
    AnalyticAt ℝ (shot f g σ S H) (H u) ∧ deriv (shot f g σ S H) (H u) ≠ 0 := by
  obtain ⟨ha,hb⟩ := shot_chart hS hσ h
  have hd := (shot_chart hS (neg_ne_zero.mpr hσ) h.reverse).1
  rw [← shot_eq hS.1 h.flight] at hd
  have he := ((hd.differentiableAt.hasDerivAt.comp (H u)
    ha.differentiableAt.hasDerivAt).congr_of_eventuallyEq
      (show id =ᶠ[𝓝 (H u)] _ from hb.mono fun _ h => h.symm)).unique (hasDerivAt_id _)
  exact ⟨ha,right_ne_zero_of_mul (he ▸ one_ne_zero)⟩

theorem deriv_pos_of_ends {F : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (ha : AnalyticOnNhd ℝ F (Icc a b)) (hn : ∀ t ∈ Icc a b, deriv F t ≠ 0)
    (he : F a < F b) : ∀ t ∈ Icc a b, 0 < deriv F t := by
  obtain ⟨c,hc,hd⟩ := exists_hasDerivAt_eq_slope F (deriv F) hab ha.continuousOn
    (fun x hx => (ha x (Ioo_subset_Icc_self hx)).differentiableAt.hasDerivAt)
  have hp : 0 < deriv F c := hd.symm ▸ div_pos (sub_pos.mpr he) (sub_pos.mpr hab)
  intro t ht
  by_contra! h
  obtain ⟨s,hs,hs'⟩ := isPreconnected_Icc.intermediate_value ht (Ioo_subset_Icc_self hc)
    ha.deriv.continuousOn (show (0 : ℝ) ∈ Icc (deriv F t) (deriv F c) from ⟨h,hp.le⟩)
  exact hn _ hs hs'

theorem section_of_passages {a b : ℝ} (hS : RegularSection S H) (hσ : σ ∈ signs)
    (hab : a < b) (h : ∀ r ∈ Icc a b, ∃ u v, H u = r ∧ Passage f g σ S u v)
    (he : shot f g σ S H a < shot f g σ S H b) :
    SectionMap f g S H σ (Icc a b) (shot f g σ S H) := by
  have hn : σ ≠ 0 := by rcases hσ with h | h <;> change σ = _ at h <;> simp [h]
  have hr (r) (hr : r ∈ Icc a b) :
      AnalyticAt ℝ (shot f g σ S H) r ∧ deriv (shot f g σ S H) r ≠ 0 := by
    obtain ⟨u,v,rfl,hp⟩ := h r hr
    exact shot_regular hS hn hp
  have ha : AnalyticOnNhd ℝ (shot f g σ S H) (Icc a b) := fun r h => (hr r h).1
  refine ⟨hS.vertical,hσ,ha,fun r ht => ⟨deriv_pos_of_ends hab ha
    (fun r h => (hr r h).2) he r ht,?_⟩⟩
  obtain ⟨u,v,rfl,hp⟩ := h r ht
  exact ⟨u,v,rfl,(shot_eq hS.1 hp.flight).symm,hp.flight⟩

end
end SmalePugh.Proof
end

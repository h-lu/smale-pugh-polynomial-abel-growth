module

public import SmalePugh.Proof.OvalChart
public import SmalePugh.Proof.Circuits

/-!
# Simultaneous preservation with two signs of the shift

For finiteness one can count the union of the two fields. This avoids
any restriction on the multiplicity of the selected fixed points,
including the origin.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Oval
open Support Support.Planar Support.Flow
@[expose] public section

def Witness (p : Pair) (U : Set ℝ) (δ η : ℝ) : Prop :=
  ∀ f g, field f g = vector p δ η (η^2) →
    ∃ C, LimitCycle f g C ∧ ∃ u, C ∩ sectionSet = {u} ∧ height (η^2) u ∈ U

variable {p : Pair} {r s δ : ℝ} {T : ℝ × Control → ℝ} {V : Set Control} {U : Set ℝ}

theorem shift_side (hV : V ∈ 𝓝 (seed 0))
    (hc : ContinuousAt T (s,seed 0)) (hne : T (s,seed 0) ≠ s) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∃ γ, (γ = δ ∨ γ = -δ) ∧ seed γ ∈ V ∧
      γ * (T (s,seed γ) - s) < 0 := by
  have h₀ : Tendsto seed (𝓝 0) (𝓝 (seed 0)) :=
    (show Continuous seed by unfold seed; fun_prop).continuousAt
  have h : Tendsto (fun x => T (s,seed x)) (𝓝 0) (𝓝 (T (s,seed 0))) :=
    hc.tendsto.comp (tendsto_const_nhds.prodMk_nhds h₀)
  have hm : Tendsto (fun x : ℝ => -x) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0:ℝ))
      (continuous_neg.tendsto (0:ℝ)))
  rcases hne.lt_or_gt with hl | hr
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (h₀ hV),
      mem_nhdsWithin_of_mem_nhds (h (gt_mem_nhds hl))] with x hx hv ht
    exact ⟨x,Or.inl rfl,hv,mul_neg_of_pos_of_neg hx (sub_neg.mpr ht)⟩
  · filter_upwards [self_mem_nhdsWithin,(h₀.comp hm) hV,
      (h.comp hm) (lt_mem_nhds hr)] with x hx hv ht
    exact ⟨-x,Or.inr rfl,hv,mul_neg_of_neg_of_pos (neg_neg_of_pos hx) (sub_pos.mpr ht)⟩

theorem witness_of_sign (hI : Icc r s ⊆ U) (hrs : r < s) (hr : r ∈ closed p 0)
    (hV : V ∈ 𝓝 (seed δ))
    (hq : ∀ a ∈ Icc r s, ∀ q ∈ V, Shot p a q (T (a,q)) ∧ ContinuousAt T (a,q) ∧
      AnalyticAt ℝ (fun t => T (t,q)) a ∧ 0 < deriv (fun t => T (t,q)) a)
    (hδ : δ * (T (s,seed δ) - s) < 0) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), Witness p U δ η := by
  have h₀ := hq r (left_mem_Icc.mpr hrs.le) _ (mem_of_mem_nhds hV)
  have h₁ := hq s (right_mem_Icc.mpr hrs.le) _ (mem_of_mem_nhds hV)
  obtain ⟨m,hm,he⟩ := h₀.1.shift hr.1
  rw [hr.2] at he
  have hstrict : (T (r,seed δ) - r) * (T (s,seed δ) - s) < 0 := by
    rw [he,mul_comm δ,mul_assoc]
    exact mul_neg_of_pos_of_neg hm hδ
  have hv : Tendsto (control δ) (𝓝[>] 0) (𝓝 (seed δ)) :=
    (control_limit δ).mono_left nhdsWithin_le_nhds
  have hneg : ∀ᶠ η in 𝓝[>] (0:ℝ),
      (T (r,control δ η) - r) * (T (s,control δ η) - s) < 0 := by
    have ha := h₀.2.1.tendsto.comp (tendsto_const_nhds.prodMk_nhds hv)
    have hb := h₁.2.1.tendsto.comp (tendsto_const_nhds.prodMk_nhds hv)
    exact ((ha.sub_const r).mul (hb.sub_const s)).eventually (gt_mem_nhds hstrict)
  filter_upwards [self_mem_nhdsWithin,hv hV,hneg] with η hη hqη hn
  intro f g hfg
  have hq' (a) (ha : a ∈ Icc r s) := hq a ha _ (show control δ η ∈ V from hqη)
  have ht : AnalyticOnNhd ℝ (fun t => T (t,control δ η)) (Icc r s) :=
    fun t h => (hq' t h).2.2.1
  have hs : SectionMap f g sectionSet (height (η^2)) 1 (Icc r s)
      (fun t => T (t,control δ η)) :=
    ⟨vertical (pow_ne_zero _ (show 0 < η from hη).ne'),by simp [signs],ht,
      fun a ha => ⟨(hq' a ha).2.2.2,(hq' a ha).1.to_flight hη hfg⟩⟩
  obtain ⟨C,hc,u,hu,hi⟩ := cycle_of_bracket (I := (r,s)) hs
    ⟨hrs,ht.continuousOn.sub continuousOn_id,hn⟩
  exact ⟨C,hc,u,hu,hI (Ioo_subset_Icc_self hi)⟩

theorem witness (hr : r ∈ isolated p 0) (hU : U ∈ 𝓝 r) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ),
      Witness p U δ η ∨ Witness p U (-δ) η := by
  obtain ⟨T,hT⟩ := return_chart hr.1.1
  obtain ⟨K,hK,V,hV,h⟩ := mem_nhds_prod_iff.mp hT
  obtain ⟨ε,hε,hiso⟩ := hr.2
  have hn := inter_mem (inter_mem hK hU)
    (inter_mem ((return_open p 0).mem_nhds hr.1.1) (Metric.ball_mem_nhds r hε))
  obtain ⟨a,s,ha,hs,hI⟩ := small_interval hn
  have hi := (Icc_subset_Icc_left ha.le (b := s)).trans hI
  have hs' := hi (right_mem_Icc.mpr hs.le)
  have h' := h (show (s,seed 0) ∈ K ×ˢ V from ⟨hs'.1.1,mem_of_mem_nhds hV⟩)
  have hne : T (s,seed 0) ≠ s := by
    rw [h'.1.at_seed hs'.2.1]
    exact fun he => hs.ne' (hiso s ⟨hs'.2.1,he⟩
      (by simpa only [Metric.mem_ball,Real.dist_eq] using hs'.2.2))
  filter_upwards [shift_side (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hV))
    h'.2.1 hne] with δ hd
  obtain ⟨γ,hγ,hv,hd⟩ := hd
  have hw := witness_of_sign (T := T) (U := U) (fun t ht => (hi ht).1.2) hs hr.1
    (mem_interior_iff_mem_nhds.mp hv)
    (fun t ht q hq => h (show (t,q) ∈ K ×ˢ V from ⟨(hi ht).1.1,hq⟩)) hd
  rcases hγ with rfl | rfl
  · exact hw.mono fun _ h => Or.inl h
  · exact hw.mono fun _ h => Or.inr h

end
end SmalePugh.Proof.Oval
end

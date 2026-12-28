module

public import SmalePugh.Proof.Transverse

/-!
# From isolation of a fixed point to isolation of a whole periodic image

A compact subsegment of the section has an interval of heights about the
fixed height. The minimum height of a nearby periodic image on the segment
has both a successor and a predecessor there. Monotonicity forces equality.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof
open Support Support.Planar Support.Flow
public section

theorem interval_image_nhds {T : ℝ → ℝ} {r : ℝ} {I : Set ℝ}
    (hI : I ∈ 𝓝 r) (hT : ContinuousOn T I) (ht : InjOn T I) : T '' I ∈ 𝓝 (T r) := by
  obtain ⟨a,b,ha,hb,hs⟩ := small_interval hI
  have hab := (ha.trans hb).le
  have h := hT.mono hs
  have h₀ := left_mem_Icc.mpr hab
  have h₁ := right_mem_Icc.mpr hab
  have hr : r ∈ Icc a b := ⟨ha.le,hb.le⟩
  refine mem_of_superset ?_ (image_mono hs)
  rcases h.strictMonoOn_of_injOn_Icc' hab (ht.mono hs) with hx | hx
  · exact mem_of_superset (Icc_mem_nhds (hx h₀ hr ha) (hx hr h₁ hb))
      (intermediate_value_Icc hab h)
  · exact mem_of_superset (Icc_mem_nhds (hx hr h₁ hb) (hx h₀ hr ha))
      (intermediate_value_Icc' hab h)

variable {sect : Set Plane} {H : Plane → ℝ} {u : Plane} {f g : BiPoly}
  {σ r : ℝ} {I : Set ℝ} {T : ℝ → ℝ}

theorem short_section (hv : Vertical sect H) (hu : u ∈ sect) :
    ∃ ε : ℝ, 0 < ε ∧
      let K := {u.1} ×ˢ Metric.closedBall u.2 ε
      K ⊆ sect ∧ H '' K ∈ 𝓝 (H u) := by
  obtain ⟨⟨a,J,hJ,rfl⟩,hi,hc⟩ := hv
  obtain ⟨ε,hε,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hJ.mem_nhds hu.2)
  have ha : u.1 = a := hu.1
  let p : ℝ → Plane := fun y => (u.1,y)
  have hm : MapsTo p (Metric.closedBall u.2 ε) ({a} ×ˢ J) := fun _ hy => ⟨ha,hs hy⟩
  have he : InjOn (H ∘ p) (Metric.closedBall u.2 ε) :=
    fun _ hx _ hy h => congrArg Prod.snd (hi (hm hx) (hm hy) h)
  have hp : Continuous p := continuous_const.prodMk continuous_id
  refine ⟨ε,hε,fun x hx => ⟨(show x.1 = u.1 from hx.1).trans ha,hs hx.2⟩,?_⟩
  exact mem_of_superset (interval_image_nhds (Metric.closedBall_mem_nhds _ hε)
    (hc.comp hp.continuousOn hm) he)
    (fun _ ⟨t,ht,heq⟩ => ⟨p t,⟨rfl,ht⟩,heq⟩)

theorem isolate_return (hv : Vertical sect H) (hσ : σ ∈ signs)
    (hI : I ∈ 𝓝 r) (hT : ContinuousOn T I) (hm : StrictMonoOn T I)
    (hflight : ∀ s ∈ I, ∃ u v, H u = s ∧ H v = T s ∧ Flight f g σ sect u v)
    (he : T r = r) (hi : ∀ᶠ s in 𝓝 r, T s = s → s = r) :
    ∃ C, LimitCycle f g C ∧ ∃ u, C ∩ sect = {u} ∧ H u = r := by
  obtain ⟨u,v,hu,hv',h⟩ := hflight r (mem_of_mem_nhds hI)
  have huv : v = u := hv.2.1 h.2.1 h.1 (hv'.trans (he.trans hu.symm))
  subst v
  obtain ⟨C,hc,hsect⟩ := closed_flight hσ h
  refine ⟨C,⟨hc,?_⟩,u,hsect,hu⟩
  have huc : u ∈ C := (show u ∈ C ∩ sect by simp [hsect]).1
  obtain ⟨ε,hε,hK,hKH⟩ := short_section hv h.1
  let K := {u.1} ×ˢ Metric.closedBall u.2 ε
  have hk : IsClosed K := (isCompact_singleton.prod (isCompact_closedBall _ _)).isClosed
  rw [hu] at hKH
  let J := I ∩ H '' K
  have hJ : J ∈ 𝓝 r := inter_mem hI hKH
  have hs : J ⊆ I := inter_subset_left
  have him := interval_image_nhds hJ (hT.mono hs) (hm.injOn.mono hs)
  rw [he] at him
  have hpre : T ⁻¹' (H '' K) ∈ 𝓝 r :=
    (hT.continuousAt hI).preimage_mem_nhds (by rwa [he])
  let N := I ∩ T ⁻¹' (H '' K) ∩ T '' J ∩ {s | T s = s → s = r}
  have hN : N ∈ 𝓝 (H u) := hu.symm ▸ (inter_mem (inter_mem (inter_mem hI hpre) him) hi :
    N ∈ 𝓝 r)
  obtain ⟨O,hO,huO,hON⟩ := mem_nhdsWithin.mp ((hv.2.2 u h.1) hN : H ⁻¹' N ∈ 𝓝[sect] u)
  obtain ⟨U,hU,hcu,hall⟩ := orbit_crossing hc huc h.2.2.1 hε
  refine ⟨U \ (K \ O),hU.sdiff (hk.sdiff hO),fun p hp => ⟨hcu hp,?_⟩,?_⟩
  · intro hx
    have e : p = u := by
      simpa only [hsect,mem_singleton_iff] using (show p ∈ C ∩ sect from ⟨hp,hK hx.1⟩)
    exact hx.2 (e.symm ▸ huO)
  intro D hd hD
  obtain ⟨p,hp,hmin⟩ := ((compact_orbit hd).inter_right hk).exists_isMinOn
    (hall D hd (hD.trans sdiff_subset)) (hv.2.2.mono (inter_subset_right.trans hK))
  have hps := hK hp.2
  have hpO : p ∈ O := Classical.byContradiction fun hno => (hD hp.1).2 ⟨hp.2,hno⟩
  have hn : H p ∈ N := hON ⟨hpO,hps⟩
  have hpi : H p ∈ I := hn.1.1.1
  have hle : H p ≤ T (H p) := by
    obtain ⟨a,b,ha,hb,hf⟩ := hflight _ hpi
    have hap := hv.2.1 hf.1 hps ha
    subst a
    rw [← hb]
    exact hmin (show b ∈ D ∩ K from ⟨(flight_iff hd hσ hf).mp hp.1,
      hv.2.1.mem_of_mem_image hK hf.2.1 (by rw [hb]; exact hn.1.1.2)⟩)
  obtain ⟨s,hsJ,hsT⟩ := hn.1.2
  have hge : T (H p) ≤ H p := by
    obtain ⟨a,b,ha,hb,hf⟩ := hflight _ hsJ.1
    have hbp := hv.2.1 hf.2.1 hps (hb.trans hsT)
    subst b
    have haD := (flight_iff hd hσ hf).mpr hp.1
    have haK := hv.2.1.mem_of_mem_image hK hf.1 (by rw [ha]; exact hsJ.2)
    have hpa : H p ≤ H a := hmin (show a ∈ D ∩ K from ⟨haD,haK⟩)
    exact (hm.monotoneOn hpi hsJ.1 (ha ▸ hpa)).trans hsT.le
  have hpu : p = u := hv.2.1 hps h.1 ((hn.2 (le_antisymm hge hle)).trans hu.symm)
  exact orbit_eq hd hc hp.1 (hpu.symm ▸ huc)

end
end SmalePugh.Proof
end

module

public import SmalePugh.Proof.Passage

/-!
# Transverse hits and persistence of an open segment of flight
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace SmalePugh.Proof
open Support Support.Planar Support.Flow
public section

theorem compact_uniform {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {K : Set Y} (hk : IsCompact K) {x : X} {P : X → Y → Prop}
    (h : ∀ y ∈ K, ∀ᶠ z : X × Y in 𝓝 (x,y), P z.1 z.2) :
    ∀ᶠ a in 𝓝 x, ∀ b ∈ K, P a b := by
  let S := {z : X × Y | P z.1 z.2}
  obtain ⟨u,v,hu,_,hx,hv,hs⟩ := generalized_tube_lemma (isCompact_singleton (x := x)) hk
    (isOpen_interior (s := S)) (by
      rintro ⟨a,b⟩ ⟨(ha : a = x),hb⟩
      subst a
      exact mem_interior_iff_mem_nhds.mpr (h b hb))
  filter_upwards [hu.mem_nhds (hx (mem_singleton _))] with a ha b hb
  exact interior_subset (hs (show (a,b) ∈ u ×ˢ v from ⟨ha,hv hb⟩))

theorem hit_time {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    {F : P × ℝ → ℝ} {r : P} {t d : ℝ}
    (ha : AnalyticAt ℝ F (r,t)) (hd : HasDerivAt (fun y => F (r,y)) d t) (hn : d ≠ 0) :
    ∃ τ : P → ℝ, AnalyticAt ℝ τ r ∧ τ r = t ∧
      (∀ᶠ x in 𝓝 r, F (x,τ x) = F (r,t)) ∧
      ∀ᶠ z in 𝓝 (r,t), F z = F (r,t) ↔ τ z.1 = z.2 := by
  have hf := ha.contDiffAt (n := ω)
  have hi : (fderiv ℝ F (r,t) ∘L ContinuousLinearMap.inr ℝ P ℝ).IsInvertible := by
    have he := (ha.differentiableAt.hasFDerivAt.comp t (hasFDerivAt_prodMk_right r t)).fderiv
    rw [← he,Function.comp_def,hd.hasFDerivAt.fderiv]
    have hb : Function.Bijective (ContinuousLinearMap.toSpanSingleton ℝ d) := by
      exact ⟨fun _ _ h => mul_right_cancel₀ hn h,fun y => ⟨y/d,div_mul_cancel₀ _ hn⟩⟩
    exact ⟨ContinuousLinearEquiv.ofBijective _
      (LinearMap.ker_eq_bot.mpr hb.1) (LinearMap.range_eq_top.mpr hb.2), rfl⟩
  exact ⟨_,(hf.contDiffAt_implicitFunction (by simp) hi).analyticAt,
    hf.implicitFunction_apply_self (by simp) hi,
    hf.eventually_apply_implicitFunction (by simp) hi,
    hf.eventually_apply_eq_iff_implicitFunction (by simp) hi⟩

variable {S : Set Plane} {a r T : ℝ} {X : ℝ × ℝ → Plane} {τ : ℝ → ℝ}

theorem interior_avoids
    (ht : ContinuousAt τ r) (he : τ r = T) (hT : 0 < T)
    (hc : ∀ t ∈ Icc 0 T, ContinuousAt X (r,t))
    (h : ∀ t ∈ Ioo 0 T, X (r,t) ∉ closure S)
    (h₀ : ∀ᶠ z in 𝓝 (r,(0:ℝ)), X z ∈ S → z.2 = 0)
    (h₁ : ∀ᶠ z in 𝓝 (r,T), X z ∈ S → z.2 = τ z.1) :
    ∀ᶠ s in 𝓝 r, ∀ t ∈ Ioo 0 (τ s), X (s,t) ∉ S := by
  let u : ℝ × ℝ → ℝ × ℝ := fun z => (z.1,z.2*τ z.1)
  have hu (t : ℝ) : Tendsto u (𝓝 (r,t)) (𝓝 (r,t*T)) := by
    rw [← he]
    exact continuousAt_fst.tendsto.prodMk_nhds
      (continuousAt_snd.mul (ht.comp continuousAt_fst)).tendsto
  have hb : ∀ᶠ s in 𝓝 r, ∀ t ∈ Icc (0:ℝ) 1,
      t*τ s ∈ Ioo 0 (τ s) → X (s,t*τ s) ∉ S := by
    apply compact_uniform isCompact_Icc
    intro t ht
    rcases ht.1.eq_or_lt with h' | h'
    · subst t
      filter_upwards [(hu 0).eventually (by rw [zero_mul]; exact h₀ :
        ∀ᶠ z in 𝓝 (r,0*T), X z ∈ S → z.2 = 0)] with z hz hpos hm
      exact hpos.1.ne' (hz hm)
    rcases ht.2.eq_or_lt with h'' | h''
    · subst t
      filter_upwards [(hu 1).eventually (by rw [one_mul]; exact h₁ :
        ∀ᶠ z in 𝓝 (r,1*T), X z ∈ S → z.2 = τ z.1)] with z hz hpos hm
      exact hpos.2.ne (hz hm)
    have hmem : t*T ∈ Ioo 0 T := ⟨mul_pos h' hT,mul_lt_of_lt_one_left hT h''⟩
    have hs := (hc _ (Ioo_subset_Icc_self hmem)).tendsto.eventually
      (isClosed_closure.isOpen_compl.eventually_mem (h _ hmem))
    filter_upwards [(hu t).eventually hs] with z hz _ hm
    exact hz (subset_closure hm)
  filter_upwards [hb] with s hs t ht
  have hp := ht.1.trans ht.2
  have hu' := hs (t/τ s) ⟨(div_pos ht.1 hp).le,((div_lt_one hp).mpr ht.2).le⟩
  rwa [div_mul_cancel₀ _ hp.ne',imp_iff_right ht] at hu'

end
end SmalePugh.Proof
end

module

public import SmalePugh.Proof.FirstReturn

/-!
# Time changes with finitely many stops

The integral equation is transported by the clock. This avoids
differentiating its inverse where the original speed is zero.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof
open Support Support.Flow Support.Planar
public section

theorem continuous_inverse_compact {E F : Type} [TopologicalSpace E] [Nonempty E]
    [TopologicalSpace F] [T2Space F] {K : Set E} (hK : IsCompact K)
    {f : E → F} (hf : Continuous f) (hi : InjOn f K) :
    ContinuousOn (Function.invFunOn f K) (f '' K) := by
  rintro _ ⟨x,hx,rfl⟩
  apply tendsto_nhds.mpr
  intro O hO hxO
  rw [hi.leftInvOn_invFunOn hx] at hxO
  have h : IsClosed (f '' (K \ O)) := ((hK.inter_right hO.isClosed_compl).image hf).isClosed
  have he : f x ∉ f '' (K \ O) := by
    rintro ⟨y,hy,he⟩
    exact hy.2 ((hi hx hy.1 he.symm) ▸ hxO)
  filter_upwards [self_mem_nhdsWithin,
    (h.isOpen_compl.eventually_mem he).filter_mono nhdsWithin_le_nhds] with z hz hn
  obtain ⟨hs,hz'⟩ := Function.invFunOn_pos (show ∃ u ∈ K, f u = z from hz)
  exact Classical.byContradiction fun hn' => hn ⟨_,⟨hs,hn'⟩,hz'⟩

theorem equal_rates {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} {x y v : ℝ → E} (hab : a < b)
    (hx : ∀ t ∈ Icc a b, HasDerivWithinAt x (v t) (Icc a b) t)
    (hy : ∀ t ∈ Icc a b, HasDerivWithinAt y (v t) (Icc a b) t)
    (he : x a = y a) : EqOn x y (Icc a b) := by
  have hd (t) (ht : t ∈ Icc a b) : HasDerivWithinAt (x-y) 0 (Icc a b) t := by
    simpa only [sub_self] using (hx _ ht).sub (hy _ ht)
  intro t ht
  have h := (convex_Icc a b).is_const_of_fderivWithin_eq_zero
    (𝕜 := ℝ) (fun u hu => (hd _ hu).differentiableWithinAt)
    (fun u hu => by rw [(hd _ hu).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hab _ hu)]
                    ext; simp)
    ht (left_mem_Icc.mpr hab.le)
  exact sub_eq_zero.mp (show x t - y t = 0 by simpa only [Pi.sub_apply,he,sub_self] using h)

theorem slow_clock {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : ℝ} (hT : 0 < T) {x : ℝ → E} {w : ℝ → ℝ} {F : E → E} (hF : Continuous F)
    (hw : ContinuousOn w (Icc 0 T)) (hn : ∀ t ∈ Icc 0 T, 0 ≤ w t)
    {N : Set ℝ} (hN : N.Finite) (hp : ∀ t ∈ Icc 0 T, t ∉ N → 0 < w t)
    (hx : ∀ t ∈ Icc 0 T, HasDerivWithinAt x (w t • F (x t)) (Icc 0 T) t) :
    ∃ (S : ℝ) (φ : ℝ → ℝ) (z : ℝ → E), 0 < S ∧ StrictMonoOn φ (Icc 0 T) ∧
      φ '' Icc 0 T = Icc 0 S ∧ φ 0 = 0 ∧ φ T = S ∧
      Follows (fun _ => F) 0 S (x 0) z ∧ ∀ t ∈ Icc 0 T, z (φ t) = x t := by
  let g : Arc 0 T ℝ := Arc.restrict ((uIcc_of_le hT.le).symm ▸ hw)
  let φ := fun t => ∫ s in (0:ℝ)..t, Arc.out g s
  have hg (s) (hs : s ∈ Icc 0 T) : Arc.out g s = w s :=
    Arc.out_mem _ (show s ∈ uIcc 0 T by rwa [uIcc_of_le hT.le])
  have hc : Continuous φ := continuous_iff_continuousAt.mpr fun t =>
    (Arc.deriv_primitive g t).continuousAt
  have hd (t) (ht : t ∈ Icc 0 T) : HasDerivAt φ (w t) t :=
    (hg t ht) ▸ Arc.deriv_primitive g t
  have hm : StrictMonoOn φ (Icc 0 T) := by
    intro a ha b hb hab
    apply sub_pos.mp
    unfold φ
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((Arc.continuous_out g).intervalIntegrable 0 a) ((Arc.continuous_out g).intervalIntegrable a b),
      add_sub_cancel_left]
    have hs : Icc a b ⊆ Icc 0 T := Icc_subset_Icc ha.1 hb.2
    apply intervalIntegral.integral_pos hab (Arc.continuous_out g).continuousOn
    · intro s h
      rw [hg s (hs (Ioc_subset_Icc_self h))]
      exact hn _ (hs (Ioc_subset_Icc_self h))
    · obtain ⟨s,h,hn'⟩ := (Ioo_infinite hab).exists_notMem_finite hN
      have hs' := Ioo_subset_Icc_self h
      exact ⟨s,hs',by rw [hg s (hs hs')]; exact hp _ (hs hs') hn'⟩
  have h₀ : φ 0 = 0 := intervalIntegral.integral_same
  have hS : 0 < φ T := h₀ ▸ hm (left_mem_Icc.mpr hT.le) (right_mem_Icc.mpr hT.le) hT
  have him := hc.continuousOn.image_Icc_of_monotoneOn hT.le hm.monotoneOn
  rw [h₀] at him
  let ψ := Function.invFunOn φ (Icc 0 T)
  have hcψ : ContinuousOn ψ (Icc 0 (φ T)) := him ▸ continuous_inverse_compact isCompact_Icc hc hm.injOn
  have hψ : MapsTo ψ (Icc 0 (φ T)) (Icc 0 T) := by
    rw [← him]
    exact fun _ h => (Function.invFunOn_pos h).1
  let z := x ∘ ψ
  have hcZ : ContinuousOn z (Icc 0 (φ T)) :=
    (show ContinuousOn x (Icc 0 T) from fun u hu => (hx _ hu).continuousWithinAt).comp hcψ hψ
  have he (t) (ht : t ∈ Icc 0 T) : z (φ t) = x t := congrArg x (hm.injOn.leftInvOn_invFunOn ht)
  let V := IccExtend hS.le ((Icc 0 (φ T)).domRestrict (F ∘ z))
  have hv : Continuous V :=
    (continuousOn_iff_continuous_domRestrict.mp (hF.comp_continuousOn hcZ)).comp continuous_projIcc
  have hv' (t) (ht : t ∈ Icc 0 (φ T)) : V t = F (z t) := IccExtend_of_mem _ _ ht
  let Y := fun t => x 0 + ∫ s in (0:ℝ)..t, V s
  have dy (t) : HasDerivAt Y (V t) t :=
    (intervalIntegral.integral_hasDerivAt_right (hv.intervalIntegrable 0 t)
      hv.stronglyMeasurable.stronglyMeasurableAtFilter hv.continuousAt).const_add _
  have hxY : EqOn x (Y ∘ φ) (Icc 0 T) := by
    apply equal_rates hT hx _ (by simp [Y,h₀])
    intro t ht
    have h := (dy _).scomp t (hd _ ht)
    rw [hv' _ (him ▸ mem_image_of_mem φ ht),he _ ht] at h
    exact h.hasDerivWithinAt
  have hz : EqOn z Y (Icc 0 (φ T)) := by
    rw [← him]
    rintro _ ⟨t,ht,rfl⟩
    exact (he _ ht).trans (hxY ht)
  refine ⟨φ T,φ,z,hS,hm,him,h₀,rfl,?_ ,he⟩
  unfold Follows
  rw [uIcc_of_le hS.le]
  refine ⟨by simpa only [h₀] using he _ (left_mem_Icc.mpr hT.le),hcZ,fun t ht => ?_⟩
  dsimp only
  rw [← hv' _ ht]
  exact (dy _).hasDerivWithinAt.congr hz (hz ht)

end
end SmalePugh.Proof
end

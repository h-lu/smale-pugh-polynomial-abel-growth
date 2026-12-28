module

public import SmalePugh.Proof.RegularBand

/-!
# Persistence of actual solutions in a prescribed open tube

The approximating fields need no common Lipschitz constant. Only the
limiting field supplies the constant in the comparison estimate.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal
namespace SmalePugh.Proof.Scalar
open Support
public section

variable {ι : Type} {l : Filter ι} {F : RHS} {G : ι → RHS} {U : Set (ℝ × ℝ)}
  {x : ℝ → ℝ} {a b r ε : ℝ} {u : ι → ℝ} {Safe : ι → ℝ → ℝ → Prop}

theorem comparison_tolerance (K : ℝ≥0) (T : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ v : ℝ, |v-r| < η → gronwallBound (dist r v) K η T < ε := by
  have hc : Continuous (fun t => gronwallBound t K t T) := by
    unfold gronwallBound
    split_ifs <;> fun_prop
  obtain ⟨η,hη,h⟩ := (((hc.tendsto 0).eventually
    (gt_mem_nhds (show gronwallBound 0 K 0 T < ε by simpa only [gronwallBound_ε0_δ0]))).filter_mono
      (nhdsWithin_le_nhds (s := Ioi 0)) |>.and self_mem_nhdsWithin).exists
  have hpos : 0 < η := h
  refine ⟨η,hpos,fun v hv => ?_⟩
  have hle : dist r v ≤ η := by rw [dist_comm,Real.dist_eq]; exact hv.le
  refine lt_of_le_of_lt ?_ hη
  unfold gronwallBound
  split_ifs <;> gcongr

theorem track (hab : a ≤ b) (hx : Follows F a b r x) (hu : IsOpen U)
    (hs : ∀ t ∈ Icc a b, (t,x t) ∈ U)
    (hF : ∀ C, IsCompact C → C ⊆ U → RegularOn F C)
    (hG : ∀ C, IsCompact C → C ⊆ U → ∀ᶠ i in l, RegularOn (G i) C)
    (he : ∀ C, IsCompact C → C ⊆ U → ∀ δ : ℝ, 0 < δ →
      ∀ᶠ i in l, ∀ z ∈ C, dist (G i z.1 z.2) (F z.1 z.2) < δ ∧ Safe i z.1 z.2)
    (hr : Tendsto u l (𝓝 r)) (hε : 0 < ε) :
    ∀ᶠ i in l, ∃ y, Follows (G i) a b (u i) y ∧
      ∀ t ∈ Icc a b, dist (y t) (x t) < ε ∧ (t,y t) ∈ U ∧ Safe i t (y t) := by
  have hc := (on_segment hab hx).1
  obtain ⟨ρ,hρ,C,hC,hCU,hband⟩ := band hu hc hs
  obtain ⟨K,hK⟩ := (hF _ hC hCU).clamp hC hc hρ.le hband
  have hx' : Follows (clamped x ρ F) a b r x := by
    refine ⟨hx.1,hx.2.1,fun t ht => ?_⟩
    rw [clamp_eq ((dist_self _).le.trans hρ.le)]
    exact hx.2.2 t ht
  obtain ⟨η,hη,htol⟩ := comparison_tolerance (r := r) K (b-a) (lt_min hε hρ)
  filter_upwards [hG _ hC hCU,he _ hC hCU η hη,
    hr.eventually (Metric.ball_mem_nhds r hη)] with i hGi hei hui
  obtain ⟨L,hL⟩ := hGi.clamp hC hc hρ.le hband
  obtain ⟨y,hy⟩ := hL.solution hab (u i)
  have hy' (t) (ht : t ∈ Icc a b) :
      dist (y t) (x t) < ε ∧ dist (y t) (x t) < ρ := by
    rw [← lt_min_iff,dist_comm]
    have hd (s) (hs : s ∈ Icc a b) : dist (clamped x ρ (G i) s (y s))
        (clamped x ρ F s (y s)) ≤ η :=
      (hei _ (hband s hs _ (clip_mem hρ.le x s _))).1.le
    refine ((compare hK.lip hx' hy hd t ht).trans (gronwallBound_mono dist_nonneg hη.le
      K.coe_nonneg (sub_le_sub_right ht.2 a))).trans_lt (htol (u i) ?_)
    rwa [← Real.dist_eq]
  refine ⟨y,⟨hy.1,hy.2.1,fun t ht => ?_⟩,fun t ht => ?_⟩
  · have h := hy.2.2 t ht
    rw [clamp_eq (hy' t ((uIcc_of_le hab) ▸ ht)).2.le] at h
    exact h
  · have h := hy' t ht
    have hm := hband t ht (y t) h.2.le
    exact ⟨h.1,hCU hm,(hei _ hm).2⟩

theorem track_limit (hab : a ≤ b) (hx : Follows F a b r x) (hu : IsOpen U)
    (hs : ∀ t ∈ Icc a b, (t,x t) ∈ U)
    (hF : ∀ C, IsCompact C → C ⊆ U → RegularOn F C)
    (hf : ContinuousOn (Function.uncurry F) U)
    (hG : ∀ C, IsCompact C → C ⊆ U → ∀ᶠ i in l, RegularOn (G i) C)
    (he : ∀ z ∈ U, (∀ᶠ w in l ×ˢ 𝓝 z, Safe w.1 w.2.1 w.2.2) ∧
      Tendsto (fun w => G w.1 w.2.1 w.2.2) (l ×ˢ 𝓝 z) (𝓝 (F z.1 z.2)))
    (hr : Tendsto u l (𝓝 r)) (hε : 0 < ε) :
    ∀ᶠ i in l, ∃ y, Follows (G i) a b (u i) y ∧
      ∀ t ∈ Icc a b, dist (y t) (x t) < ε ∧ (t,y t) ∈ U ∧ Safe i t (y t) := by
  refine track hab hx hu hs hF hG ?_ hr hε
  intro C hc hsub δ hδ
  apply filter_uniform hc
  intro z hz
  obtain ⟨h₁,h₂⟩ := he _ (hsub hz)
  have h₃ : Tendsto (fun w : ι × ℝ × ℝ => F w.2.1 w.2.2) (l ×ˢ 𝓝 z) (𝓝 (F z.1 z.2)) :=
    (hf.continuousAt (hu.mem_nhds (hsub hz))).tendsto.comp tendsto_snd
  exact ((h₂.dist h₃).eventually (gt_mem_nhds (by rwa [dist_self]))).and h₁

end
end SmalePugh.Proof.Scalar
end

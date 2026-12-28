module

public import SmalePugh.Proof.Tracking

/-!
# Tracking all paths with a common clearance in a compact set
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal
namespace SmalePugh.Proof.Scalar
open Support
public section

variable {ι : Type} {l : Filter ι} {F : RHS} {G : ι → RHS}
  {C : Set (ℝ × ℝ)} {a b ρ ε : ℝ} {Safe : ι → ℝ → ℝ → Prop}

theorem track_family (hab : a ≤ b) (hc : IsCompact C) (hρ : 0 < ρ)
    (hF : RegularOn F C) (hG : ∀ᶠ i in l, RegularOn (G i) C)
    (he : ∀ η : ℝ, 0 < η →
      ∀ᶠ i in l, ∀ z ∈ C, dist (G i z.1 z.2) (F z.1 z.2) < η ∧ Safe i z.1 z.2)
    (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ r x, Follows F a b r x →
      (∀ t ∈ Icc a b, ∀ u ∈ closedBall (x t) ρ, (t,u) ∈ C) →
      ∃ y, Follows (G i) a b r y ∧ ∀ t ∈ Icc a b, dist (y t) (x t) < ε ∧ Safe i t (y t) := by
  obtain ⟨K,hK⟩ := hF.2
  obtain ⟨η,hη,htol⟩ := comparison_tolerance (r := 0) K (b-a) (lt_min hε hρ)
  have hu : gronwallBound 0 K η (b-a) < min ε ρ := by
    simpa using htol 0 (by simpa)
  filter_upwards [hG,he η hη] with i hG he r x hx hs
  obtain ⟨L,hL⟩ := hG.clamp hc (on_segment hab hx).1 hρ.le hs
  obtain ⟨y,hy⟩ := hL.solution hab r
  have hl (t) (ht : t ∈ Icc a b) : LipschitzWith K (clamped x ρ F t) := by
    have h : LipschitzWith 1 (clip x ρ t) := (LipschitzWith.id.max_const _).min_const _
    refine LipschitzWith.of_dist_le_mul fun u v => (hK t _ _
      (hs t ht _ (clip_mem hρ.le x t u)) (hs t ht _ (clip_mem hρ.le x t v))).trans
        (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
    simpa only [NNReal.coe_one,one_mul] using h.dist_le_mul u v
  have hx' : Follows (clamped x ρ F) a b r x := by
    refine ⟨hx.1,hx.2.1,fun t ht => ?_⟩
    rw [clamp_eq ((dist_self _).le.trans hρ.le)]
    exact hx.2.2 t ht
  have hh (t) (ht : t ∈ Icc a b) : dist (y t) (x t) < ε ∧ dist (y t) (x t) < ρ := by
    have hd (s) (hs' : s ∈ Icc a b) : dist (clamped x ρ (G i) s (y s))
        (clamped x ρ F s (y s)) ≤ η :=
      (he _ (hs s hs' _ (clip_mem hρ.le x s _))).1.le
    rw [← lt_min_iff,dist_comm]
    have h := compare hl hx' hy hd t ht
    rw [dist_self] at h
    exact (h.trans (gronwallBound_mono le_rfl hη.le K.coe_nonneg
      (sub_le_sub_right ht.2 a))).trans_lt hu
  refine ⟨y,⟨hy.1,hy.2.1,fun t ht => ?_⟩,fun t ht =>
    ⟨(hh t ht).1,(he _ (hs t ht _ (hh t ht).2.le)).2⟩⟩
  have h := hy.2.2 t ht
  rw [clamp_eq (hh t ((uIcc_of_le hab) ▸ ht)).2.le] at h
  exact h

end
end SmalePugh.Proof.Scalar
end

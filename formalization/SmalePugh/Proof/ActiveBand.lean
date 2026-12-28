module

public import SmalePugh.Proof.LegTracking
import Mathlib.Tactic.Linarith

/-!
# Reference paths separated from the pole
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Compress
open Support Support.Flow Support.Lens Support.Compression Support.Planar
@[expose] public section

variable {σ b L ε a : ℝ} {p : Pair} {h : ℝ → ℝ}

theorem active_bound (p : Pair) (hb : 0 < b) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ σ ∈ signs, ∀ t ∈ Icc (0:ℝ) 1, ∀ y, b ≤ σ*(y-q p t) →
      ‖active p t y‖ ≤ B := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (p.1.continuous.continuousOn (s := Icc (0:ℝ) 1))
  have hc := (norm_nonneg _).trans (hC _ (left_mem_Icc.mpr zero_le_one))
  refine ⟨|meanB p| + C/b,by positivity,fun σ hσ t ht y hy => ?_⟩
  have he := hC _ ht
  rw [Real.norm_eq_abs] at he
  rw [Real.norm_eq_abs,active]
  refine (abs_sub _ _).trans ?_
  rw [abs_neg,abs_div]
  exact add_le_add le_rfl (div_le_div₀ hc he hb (by rwa [unit_sign hσ (hb.trans_le hy)]))

theorem active_lip {B : ℝ} (hσ : σ ∈ signs) (hx : Follows (active p) 0 1 a h)
    (hm : ∀ t ∈ Icc (0:ℝ) 1, b ≤ σ*(h t-q p t))
    (hB : ∀ σ ∈ signs, ∀ t ∈ Icc (0:ℝ) 1, ∀ y, b ≤ σ*(y-q p t) → ‖active p t y‖ ≤ B)
    {t u : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1) :
    |h t-h u| ≤ B*|t-u| := by
  simpa only [Real.norm_eq_abs] using
    (convex_Icc 0 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (Scalar.on_segment zero_le_one hx).2 (fun t h => hB _ hσ _ h _ (hm t h)) hu ht

theorem active_time (p : Pair) (hb : 0 < b) (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ σ ∈ signs, ∀ a h, Follows (active p) 0 1 a h →
      (∀ t ∈ Icc (0:ℝ) 1, b ≤ σ*(h t-q p t)) →
      ∀ s, |h (ideal false s)-h (time false δ s)| < ε := by
  obtain ⟨B,hB,h⟩ := active_bound p hb
  have he : ∀ᶠ δ in 𝓝[>] (0:ℝ), B*δ^2 < ε :=
    (((tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))).pow 2).const_mul B).eventually
      (gt_mem_nhds (by simpa))
  filter_upwards [he,small_event] with δ hδ hd σ hs a x hx hm s
  have hu := Ioo_subset_Icc_self (time_inside hd false s)
  exact (active_lip hs hx hm h (ideal_mem false s) hu).trans_lt
    ((mul_le_mul_of_nonneg_left (by rw [abs_sub_comm]; exact time_gap _ _ _) hB).trans_lt hδ)

theorem factored_bound {τ : ℝ} {I : ℝ × ℝ} {T : ℝ → ℝ} (h : Factored p τ σ I T) :
    ∃ b L : ℝ, 0 < b ∧ 0 < L ∧ ∀ a ∈ Icc I.1 I.2, ∃ h,
      Follows (active p) 0 1 a h ∧ h 1 = T a ∧
        ∀ t ∈ Icc (0:ℝ) 1, |h t| ≤ L ∧ b ≤ σ*(h t-q p t) := by
  obtain ⟨hσ,_,b,hb,hm⟩ := h
  obtain ⟨B,hB,h⟩ := active_bound p hb
  refine ⟨b,max |I.1| |I.2|+B+1,hb,by positivity,fun a ha => ?_⟩
  obtain ⟨x,hx,he,hx'⟩ := hm a ha
  refine ⟨x,hx,he,fun t ht => ⟨?_,hx' t ht⟩⟩
  have hl := active_lip hσ hx hx' h ht (left_mem_Icc.mpr zero_le_one)
  rw [hx.1,sub_zero,abs_of_nonneg ht.1] at hl
  have hm' : |a| ≤ max |I.1| |I.2| := by
    rw [abs_le]
    exact ⟨(neg_le.mpr ((neg_le_abs I.1).trans (le_max_left _ _))).trans ha.1,
      ha.2.trans ((le_abs_self _).trans (le_max_right _ _))⟩
  linarith [abs_sub_abs_le_abs_sub (x t) a,mul_le_of_le_one_right hB ht.2]

end
end SmalePugh.Proof.Compress
end

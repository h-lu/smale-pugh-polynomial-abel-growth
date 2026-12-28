module

public import SmalePugh.Proof.ReciprocalTails
import Mathlib.Tactic.Linarith

/-!
# One extra strict sign change on each reciprocal tail

The same small τ works at both ends. Beyond a fixed large height the
linear part of the factored displacement dominates a bounded error.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Compress
open Support Support.Planar Support.Compression
public section

variable {p : Pair} {σ μ τ : ℝ}

theorem far_sign (hσ : σ ∈ signs) (ht : τ * μ < 0) (L : ℝ) :
    ∃ u : ℝ, L < u ∧ ∀ w, |w-σ*u| < |μ|+1 → 0 < (factor σ τ*w-σ*u)*μ := by
  let D := (factor σ τ-1)*σ*μ
  let M := |factor σ τ| *(|μ|+1)*|μ|
  have hd : 0 < D := factor_direction hσ ht
  obtain ⟨u,hu⟩ := exists_gt (max L (M/D))
  have hdu : M < u*D := (div_lt_iff₀ hd).mp ((le_max_right _ _).trans_lt hu)
  refine ⟨u,(le_max_left _ _).trans_lt hu,fun w hw => ?_⟩
  have he : |factor σ τ*(w-σ*u)*μ| ≤ M := by
    rw [abs_mul,abs_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw.le (abs_nonneg _)) (abs_nonneg _)
  rw [show (factor σ τ*w-σ*u)*μ = u*D + factor σ τ*(w-σ*u)*μ by unfold D; ring]
  linarith [(abs_le.mp he).1]

theorem tail_bracket (hm : meanB p ≠ 0) (hσ : σ ∈ signs) (L : ℝ) :
    ∀ᶠ τ in 𝓝 (0:ℝ), τ*meanB p < 0 →
      ∃ I T, Factored p τ σ I T ∧ ∀ s ∈ Icc I.1 I.2, L < σ*s := by
  obtain ⟨R,hR,h⟩ := tails hm
  obtain ⟨u,hu⟩ := exists_gt (max R L)
  have huR := (le_max_left _ _).trans_lt hu
  have huL := (le_max_right _ _).trans_lt hu
  have he (v : ℝ) : σ*(σ*v) = v := by rw [← mul_assoc,sign_sq hσ,one_mul]
  have hi := (h σ hσ _ (show R ≤ σ*(σ*u) by rw [he]; exact huR.le)).2.1
  have hs : ∀ᶠ τ in 𝓝 0, (factor σ τ * terminal p (σ*u) - σ*u)*meanB p < 0 := by
    have hc : Continuous (fun τ => (factor σ τ * terminal p (σ*u) - σ*u)*meanB p) := by
      unfold factor
      fun_prop
    exact (hc.tendsto 0).eventually (gt_mem_nhds (by simpa [factor]))
  filter_upwards [hs] with τ ht hτ
  obtain ⟨v,hv,hf⟩ := far_sign hσ hτ u
  have hvR : R ≤ σ*(σ*v) := by rw [he]; exact (huR.trans hv).le
  have hb := hf _ (h _ hσ _ hvR).2.2.1
  let D := fun r => factor σ τ * terminal p r - r
  have hn : D (σ*u) * D (σ*v) < 0 := by
    apply neg_of_mul_neg_left _ (sq_nonneg (meanB p))
    rw [show D (σ*u)*D (σ*v)*meanB p^2 = (D (σ*u)*meanB p)*(D (σ*v)*meanB p) by ring]
    exact mul_neg_of_neg_of_pos ht hb
  have aux (a b : ℝ) (hab : a < b) (hside : ∀ s ∈ Icc a b, u ≤ σ*s)
      (hneg : D a*D b < 0) :
      Factored p τ σ (a,b) (terminal p) ∧ ∀ s ∈ Icc a b, L < σ*s := by
    have hh (s) (hs : s ∈ Icc a b) := h σ hσ s (huR.le.trans (hside s hs))
    have hc : ContinuousOn (terminal p) (Icc a b) :=
      fun s hs => (hh s hs).1.continuousWithinAt
    exact ⟨⟨hσ,⟨hab,(continuousOn_const.mul hc).sub continuousOn_id,hneg⟩,1,one_pos,
      fun s hs => (hh s hs).2.2.2⟩,fun s hs => huL.trans_le (hside s hs)⟩
  rcases hσ with h | h
  · change σ = 1 at h
    exact ⟨_,_,aux (σ*u) (σ*v) (by simpa [h]) (fun s hs => by simpa [h] using hs.1) hn⟩
  · change σ = -1 at h
    exact ⟨_,_,aux (σ*v) (σ*u) (by simpa [h]) (fun s hs => by
      have hb := hs.2
      simp only [h,neg_one_mul] at hb ⊢
      linarith) (by rwa [mul_comm])⟩

theorem small_opposite (hm : μ ≠ 0) :
    ∃ᶠ τ in 𝓝 (0:ℝ), τ * μ < 0 := by
  intro h
  rcases hm.lt_or_gt with hμ | hμ
  · obtain ⟨x,hx,hn⟩ := ((eventually_mem_set.mpr (self_mem_nhdsWithin
      (s := Ioi (0:ℝ)) (a := 0))).and (h.filter_mono nhdsWithin_le_nhds)).exists
    exact hn (mul_neg_of_pos_of_neg hx hμ)
  · obtain ⟨x,hx,hn⟩ := ((eventually_mem_set.mpr (self_mem_nhdsWithin
      (s := Iio (0:ℝ)) (a := 0))).and (h.filter_mono nhdsWithin_le_nhds)).exists
    exact hn (mul_neg_of_neg_of_pos hx hμ)

end
end SmalePugh.Proof.Compress
end

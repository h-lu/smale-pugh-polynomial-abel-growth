module

public import SmalePugh.Proof.NoOuter
import Mathlib.Tactic.Linarith

/-!
# A single radius for the disc and the union with the full real domain
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Cub
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Polynomial

theorem all_small {p : ℕ → Pair} (hp : ∀ i, NormalizedNoncenter (p i)) (hs : Shrinking p 7)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in atTop, ∀ r ∈ closed (p i) (-1), |r| < δ := by
  by_contra h
  obtain ⟨j,hj,hbad⟩ := freq_subseq (not_eventually.mp h)
  obtain ⟨l,u,x,_,_,_,_,hu,he,_⟩ := commonRadius.2 (p ∘ j) (fun n => hp _)
    (shrinking_subseq hs hj)
  obtain ⟨n,hn⟩ := (noOuter.2 u x (fun n => ⟨(hu n).1,by rw [(hu n).2.1]; exact hp _⟩)
    he _ hδ).exists
  rw [(hu n).2.1] at hn
  exact hbad (l n) hn

theorem small_of_seven {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ p, NormalizedNoncenter p → 7 ≤ zeros (DC p) (disc s) →
      ∀ r ∈ closed p (-1), |r| < δ := by
  by_contra h
  obtain ⟨s,hs,he⟩ := frequently_iff_seq_forall.mp (not_eventually.mp h)
  have hx (n : ℕ) : ∃ p, NormalizedNoncenter p ∧ 7 ≤ zeros (DC p) (disc (s n)) ∧
      ¬∀ r ∈ closed p (-1), |r| < δ := by
    by_contra! hn
    exact he n hn
  choose p hp hm hbad using hx
  have hk : Shrinking p 7 := ⟨s,hs,(hs.eventually common_disc).mono fun i hi =>
    ⟨(hi _ (hp i)).1,hm i⟩⟩
  obtain ⟨n,hn⟩ := (all_small hp hk hδ).exists
  exact hbad n hn

theorem joined_eq_disc {p : Pair} {δ : ℝ} (hδ : 0 < δ)
    (hh : ∀ r ∈ closed p (-1), |r| < δ) :
    zeros (DC p) (joined p δ) = zeros (DC p) (disc δ) := by
  rw [extension_mass]
  have h : zeros (D p) {r ∈ realDomain p | δ < |r|} = 0 := by
    apply zeros_eq_zero
    rintro r ⟨hr,ht⟩ he
    have hn := abs_pos.mp (hδ.trans ht)
    exact (hh r ((closed_deflated hn).mpr ⟨hr,he⟩)).not_ge ht.le
  rw [h,add_zero]

theorem joined_mono (p : Pair) {r s : ℝ} (h : r ≤ s) : joined p r ⊆ joined p s :=
  union_subset_union_left _ (Metric.closedBall_subset_closedBall h)

theorem jointBound : JointBound := by
  obtain ⟨δ,hδ,h⟩ := commonRadius.1
  have ht := common_disc.and ((small_of_seven hδ).and
    (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hδ)))
  obtain ⟨s,hs,he⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp ht
  refine ⟨s,hs,fun r hr p hp => ?_⟩
  obtain ⟨hc,ho,hl⟩ := he hr
  refine ⟨(hc _ hp).1,(hc _ hp).2,fun hm => ?_⟩
  apply (zeros_mono _ (joined_mono p (le_of_lt hl))).trans
  rw [joined_eq_disc hδ (ho p hp hm)]
  exact (h p hp).2

end
end SmalePugh.Proof.Cub
end

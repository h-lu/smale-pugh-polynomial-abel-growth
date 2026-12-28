module

public import SmalePugh.Proof.MovingOrder
import Mathlib.Tactic.Linarith

/-!
# Two one-sided real zero estimates at a right endpoint
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Match
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open scoped unitInterval ContDiff
open Polynomial


variable {f : ℝ → ℝ} {T : ℝ}

theorem product_negative (ha : AnalyticOnNhd ℝ f (Ioc 0 T))
    (ht : f T * deriv f T < 0) :
    zeros f (Ioc 0 T) ≤ zeros (deriv f) (Ioc 0 T) := by
  apply rolle_extra ha ordConnected_Ioc
  intro x hx he
  have hxt : x < T := hx.2.lt_of_ne (fun h => by rw [← h,he,zero_mul] at ht; exact lt_irrefl _ ht)
  have hs : Icc x T ⊆ Ioc 0 T := fun _ h => ⟨hx.1.trans_le h.1,h.2⟩
  by_contra! hn
  have hd := constant_sign isPreconnected_Ioc
    (ha.deriv.continuousOn.mono (Ioc_subset_Icc_self.trans hs))
    (fun y hy => hn y (hs (Ioc_subset_Icc_self hy)) hy.1)
  have h : 0 < f T * deriv f T := by
    rcases hd with h|h
    · have hm := strictMonoOn_of_deriv_pos (convex_Icc x T) (ha.continuousOn.mono hs)
        (by rw [interior_Icc]; exact fun t ht => h t (Ioo_subset_Ioc_self ht))
      exact mul_pos (he ▸ hm (left_mem_Icc.mpr hx.2) (right_mem_Icc.mpr hx.2) hxt)
        (h T ⟨hxt,le_rfl⟩)
    · have hm := strictAntiOn_of_deriv_neg (convex_Icc x T) (ha.continuousOn.mono hs)
        (by rw [interior_Icc]; exact fun t ht => h t (Ioo_subset_Ioc_self ht))
      exact mul_pos_of_neg_of_neg (he ▸ hm (left_mem_Icc.mpr hx.2) (right_mem_Icc.mpr hx.2) hxt)
        (h T ⟨hxt,le_rfl⟩)
  exact ht.not_ge h.le

theorem positive_minimum (ha : AnalyticOnNhd ℝ f (Ioc 0 T)) (ht : 0 < f T)
    (hc : ∀ y ∈ Ioc 0 T, deriv f y = 0 → 0 < f y) :
    zeros f (Ioc 0 T) ≤ 1 := by
  have h (x : ℝ) (hx : x ∈ Ioc 0 T) (he : f x = 0) :
      ∀ y ∈ Ioc x T, 0 < f y := by
    have hs : Icc x T ⊆ Ioc 0 T := fun _ h => ⟨hx.1.trans_le h.1,h.2⟩
    obtain ⟨z,hz,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hx.2)
      (ha.continuousOn.mono hs)
    have hl : 0 ≤ f z := by
      rcases hz.1.eq_or_lt with e|e
      · exact e ▸ he.ge
      rcases hz.2.eq_or_lt with e'|e'
      · exact e'.symm ▸ ht.le
      exact (hc _ (hs hz) (hm.isLocalMin (Icc_mem_nhds e e')).deriv_eq_zero).le
    intro y hy
    rcases hy.2.eq_or_lt with e|e
    · rwa [e]
    have hy' := Ioo_subset_Icc_self (show y ∈ Ioo x T from ⟨hy.1,e⟩)
    refine (hl.trans (hm hy')).lt_of_ne ?_
    intro he'
    have hm' : IsMinOn f (Icc x T) y := fun u hu =>
      (he'.ge.trans hl).trans (hm hu)
    exact (hc _ (hs hy') (hm'.isLocalMin (Icc_mem_nhds hy.1 e)).deriv_eq_zero).ne he'
  refine zeros_one ha (fun x hx he hd => (hc x hx hd).ne' he) ?_
  intro x hx y hy he hf
  rcases lt_trichotomy x y with e|e|e
  · exact ((h x hx he y ⟨e,hy.2⟩).ne' hf).elim
  · exact e
  exact ((h y hy hf x ⟨e,hx.2⟩).ne' he).elim

end
end SmalePugh.Proof.Match
end

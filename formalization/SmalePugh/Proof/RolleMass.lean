module

public import SmalePugh.Proof.IntervalRoots
import Mathlib.Tactic.Linarith

/-!
# Rolle's inequality with multiplicity on arbitrary real intervals
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section


variable {S : Set ℝ} {f : ℝ → ℝ}

theorem zero_order_add {x : ℝ} (ha : AnalyticAt ℝ f x) (hx : f x = 0) :
    analyticOrderAt f x = analyticOrderAt (deriv f) x + 1 := by
  simpa only [hx,sub_zero] using ha.analyticOrderAt_deriv_add_one.symm

theorem sum_order_before (ha : AnalyticOnNhd ℝ f S) (hs : OrdConnected S)
    (t : Finset {r ∈ S | f r = 0}) (x : ℝ) (hx : x ∈ S) (he : f x = 0)
    (ht : ∀ z ∈ t, z.val < x) :
    ∑ z ∈ t, analyticOrderAt f z.val ≤ zeros (deriv f) (S ∩ Iio x) := by
  classical
  induction t using Finset.induction_on_max generalizing x with
  | empty => simp
  | insert r t hr ih =>
    have hn : r ∉ t := fun h => lt_irrefl _ (hr r h)
    have h₁ : r.val < x := ht r (Finset.mem_insert_self _ _)
    have h₂ := hs.out r.2.1 hx
    obtain ⟨y,hy,hy'⟩ := exists_deriv_eq_zero (f := f) h₁
      (ha.continuousOn.mono h₂) (r.2.2.trans he.symm)
    have h₃ := h₂ (Ioo_subset_Icc_self hy)
    have h₄ : 1 ≤ analyticOrderAt (deriv f) y :=
      Order.one_le_iff_pos.mpr (pos_of_ne_zero ((ha _ h₃).deriv.analyticOrderAt_ne_zero.mpr hy'))
    have h₅ : Disjoint ({r.val} ∪ {y} : Set ℝ) (S ∩ Iio r.val) := by
      rw [disjoint_left]
      intro z hz ht'
      rcases hz with hz|hz
      · exact (lt_irrefl r.val) (Set.mem_singleton_iff.mp hz ▸ (ht'.2 : z < r.val))
      · exact (hy.1.not_ge (Set.mem_singleton_iff.mp hz ▸ (ht'.2 : z < r.val)).le)
    rw [Finset.sum_insert hn,zero_order_add (ha _ r.2.1) r.2.2]
    refine le_trans (add_le_add (add_le_add le_rfl h₄) (ih r.val r.2.1 r.2.2 hr)) ?_
    rw [← zeros_single,← zeros_single,← zeros_union _ (disjoint_singleton.mpr hy.1.ne),
      ← zeros_union _ h₅]
    exact zeros_mono _ (union_subset
      (union_subset (singleton_subset_iff.mpr ⟨r.2.1,h₁⟩) (singleton_subset_iff.mpr ⟨h₃,hy.2⟩))
      (inter_subset_inter_right _ (Iio_subset_Iio h₁.le)))

theorem rolle_budget {n : ℕ∞} (ha : AnalyticOnNhd ℝ f S) (hs : OrdConnected S)
    (h : ∀ x ∈ S, f x = 0 → zeros (deriv f) (S ∩ Iic x) + 1 ≤ n) : zeros f S ≤ n := by
  classical
  rw [zeros_roots]
  apply tsum_le_of_sum_le' (zero_le)
  intro t
  induction t using Finset.induction_on_max with
  | empty => simp
  | insert r t hr _ =>
    have hn : r ∉ t := fun h => lt_irrefl _ (hr r h)
    have hh := sum_order_before ha hs t r.val r.2.1 r.2.2 hr
    rw [Finset.sum_insert hn,zero_order_add (ha _ r.2.1) r.2.2,add_right_comm]
    refine le_trans (add_le_add (add_le_add le_rfl hh) le_rfl) (le_trans ?_ (h _ r.2.1 r.2.2))
    rw [← zeros_single,← zeros_union _ (show Disjoint ({r.val} : Set ℝ) (S ∩ Iio r.val) from disjoint_singleton_left.mpr (by simp))]
    exact add_le_add (zeros_mono _ (union_subset
      (singleton_subset_iff.mpr ⟨r.2.1,le_rfl⟩) (inter_subset_inter_right _ Iio_subset_Iic_self))) le_rfl

theorem rolle_mass (ha : AnalyticOnNhd ℝ f S) (hs : OrdConnected S) :
    zeros f S ≤ zeros (deriv f) S + 1 :=
  rolle_budget ha hs (fun _ _ _ => add_le_add (zeros_mono _ inter_subset_left) le_rfl)

theorem rolle_extra (ha : AnalyticOnNhd ℝ f S) (hs : OrdConnected S)
    (h : ∀ x ∈ S, f x = 0 → ∃ y ∈ S, x < y ∧ deriv f y = 0) :
    zeros f S ≤ zeros (deriv f) S := by
  apply rolle_budget ha hs
  intro x hx he
  obtain ⟨y,hy,hxy,h₀⟩ := h x hx he
  have hn : 1 ≤ analyticOrderAt (deriv f) y :=
    Order.one_le_iff_pos.mpr (pos_of_ne_zero ((ha _ hy).deriv.analyticOrderAt_ne_zero.mpr h₀))
  refine le_trans (add_le_add le_rfl hn) ?_
  rw [← zeros_single,← zeros_union _ (disjoint_singleton_right.mpr (fun h : y ∈ S ∩ Iic x => hxy.not_ge h.2))]
  exact zeros_mono _ (union_subset inter_subset_left (singleton_subset_iff.mpr hy))

end
end SmalePugh.Proof
end

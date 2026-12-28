module

public import SmalePugh.Proof.ClusterLimit
import Mathlib.Tactic.Linarith

/-!
# Five disjoint time intervals detect quartic polynomials with a positive weight
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Scales
open SmalePugh.Support
@[expose] public section


open Nodes Polynomial Gaps Finset

variable {P G : Polynomial ℝ} {a b : ℝ} {s : Sites}

theorem gap_root (hab : a < b) (hG : G ≠ 0) (hn : ∀ t ∈ Ioc a b, 0 ≤ G.eval t)
    (he : Nodes.mass G P a = Nodes.mass G P b) :
    ∃ t ∈ Ioc a b, P.eval t = 0 := by
  have hi := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    ((G.continuous.mul P.continuous).intervalIntegrable (0:ℝ) a)
    ((G.continuous.mul P.continuous).intervalIntegrable a b)
  change Nodes.mass G P a + (∫ t in a..b, G.eval t * P.eval t) = Nodes.mass G P b at hi
  have hz : (∫ t in a..b, G.eval t * P.eval t) = 0 := by linarith
  obtain ⟨c,hc,hc'⟩ : ∃ t ∈ Ioo a b, G.eval t ≠ 0 := by
    by_contra! hh
    exact hG (eq_of_infinite_eval_eq G 0 ((Ioo_infinite hab).mono
      fun t ht => (hh t ht).trans eval_zero.symm))
  have h₀ := Ioo_subset_Ioc_self hc
  have hp := lt_of_le_of_ne (hn c h₀) hc'.symm
  by_contra! hf
  let R := fun t => P.eval c * P.eval t
  have hR : Continuous R := continuous_const.mul P.continuous
  have hr : 0 < R c := mul_self_pos.mpr (hf c h₀)
  have ht (t) (hu : t ∈ Ioc a b) : 0 ≤ R t := by
    by_contra! h
    obtain ⟨u,hu',h'⟩ := isPreconnected_Ioc.intermediate_value hu h₀ hR.continuousOn
      (show (0:ℝ) ∈ Icc (R t) (R c) from ⟨h.le,hr.le⟩)
    exact mul_ne_zero (hf _ h₀) (hf _ hu') h'
  have hh := intervalIntegral.integral_pos hab
    (G.continuous.mul hR).continuousOn (fun t hu => mul_nonneg (hn t hu) (ht t hu))
    ⟨c,Ioo_subset_Icc_self hc,mul_pos hp hr⟩
  simp only [Pi.mul_apply,R,mul_left_comm (G.eval _) (P.eval c),
    intervalIntegral.integral_const_mul,hz,mul_zero,lt_self_iff_false] at hh

def predecessors (s : Sites) (i : Stop) : Finset ℝ :=
  insert 0 ((Finset.univ.image (stop s)).filter fun t => t < stop s i)

theorem first_mem (s : Sites) (i : Stop) : (0:ℝ) ∈ predecessors s i := mem_insert_self _ _

def prev (s : Sites) (i : Stop) := (predecessors s i).max' ⟨0,first_mem _ _⟩

theorem prev_bounds (s : Sites) (i : Stop) :
    0 ≤ prev s i ∧ prev s i < stop s i := by
  refine ⟨le_max' _ _ (first_mem _ _),?_⟩
  have hh : prev s i ∈ predecessors s i := max'_mem _ _
  rcases mem_insert.mp hh with h|h
  · rw [h]; exact stop_pos _ _
  exact (mem_filter.mp h).2

theorem early {i j : Stop} (h : stop s i < stop s j) : stop s i ≤ prev s j :=
  le_max' (predecessors s j) (stop s i) (mem_insert_of_mem (mem_filter.mpr
    ⟨mem_image_of_mem (stop s) (mem_univ i),h⟩))

theorem five_roots (s : Sites) (hG : G ≠ 0) (hn : ∀ t ∈ unitSeg, 0 ≤ G.eval t)
    (he : ∀ i, Nodes.mass G P (stop s i) = 0) (hd : P.natDegree ≤ 4) : P = 0 := by
  have hh (i) : Nodes.mass G P (prev s i) = 0 := by
    have hv : prev s i ∈ predecessors s i := max'_mem _ _
    rcases mem_insert.mp hv with h|h
    · simp [h,Nodes.mass]
    obtain ⟨j,_,hj⟩ := mem_image.mp (mem_filter.mp h).1
    exact hj ▸ he j
  have ha (i) : ∃ t ∈ Ioc (prev s i) (stop s i), P.eval t = 0 :=
    gap_root (prev_bounds s i).2 hG
      (fun t ht => hn t ⟨(prev_bounds s i).1.trans ht.1.le,ht.2.trans (stop_mem s i).2⟩)
      ((hh i).trans (he i).symm)
  choose x hx hf using ha
  have hu {i j} (h : stop s i < stop s j) : x i < x j :=
    (hx i).2.trans_lt ((early h).trans_lt (hx j).1)
  have hi : Function.Injective x := by
    intro i j h
    apply stop_inj s
    exact le_antisymm (le_of_not_gt fun he => (hu he).ne' h)
      (le_of_not_gt fun he => (hu he).ne h)
  exact eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hi hf
    (by simpa [Stop,Tag] using Nat.lt_succ_of_le hd)

end
end SmalePugh.Proof.Scales
end

module

public import SmalePugh.Proof.CrossingFactors
import Mathlib.Tactic.Linarith

/-!
# Counting partitions by their multiplicity vectors
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Fusion
open SmalePugh.Support.Growth
@[expose] public section


open Finset Real

theorem parts_card {n : ℕ} (p : Nat.Partition n) : p.parts.card ≤ n := by
  have h := Multiset.sum_map_le_sum_map (s := p.parts) (fun _ => 1) (fun i => i)
    (fun _ hi => p.parts_pos hi)
  simpa [p.parts_sum] using h

def vector {n : ℕ} (p : Nat.Partition n) (i : Fin n) : Fin (n+1) :=
  ⟨p.parts.count (i.val+1),
    Nat.lt_succ_of_le ((Multiset.count_le_card _ _).trans (parts_card p))⟩

theorem vector_inj (n : ℕ) : Function.Injective (vector (n := n)) := by
  intro p q h
  apply Nat.Partition.ext
  apply Multiset.ext.mpr
  intro i
  by_cases hi : 0 < i ∧ i ≤ n
  · have he : i-1+1 = i := by omega
    have ht : p.parts.count (i-1+1) = q.parts.count (i-1+1) :=
      congrArg Fin.val (congrFun h ⟨i-1, by omega⟩)
    rwa [he] at ht
  · have hf (r : Nat.Partition n) : r.parts.count i = 0 :=
      Multiset.count_eq_zero.mpr fun hi' => hi ⟨r.parts_pos hi', r.le_of_mem_parts hi'⟩
    rw [hf, hf]

theorem vector_total {n : ℕ} (p : Nat.Partition n) :
    ∑ i : Fin n, (vector p i).val * (i.val+1) = n := by
  let f (i : ℕ) := p.parts.count i * i
  have h : ∑ i ∈ range (n+1), f i = n := by
    rw [← sum_subset (s₁ := p.parts.toFinset)]
    · have he := sum_multiset_map_count p.parts (fun i => i)
      simpa [f, p.parts_sum, smul_eq_mul] using he.symm
    · intro i hi
      exact mem_range.mpr (Nat.lt_succ_of_le (p.le_of_mem_parts (Multiset.mem_toFinset.mp hi)))
    · intro i _ hi
      unfold f; rw [Multiset.count_eq_zero.mpr (by simpa using hi), zero_mul]
  rw [sum_range_succ', show f 0 = 0 by simp [f], add_zero, ← Fin.sum_univ_eq_sum_range] at h
  exact h

theorem card_bound {ι κ : Type} [Fintype ι] [Fintype κ] (f : ι → κ)
    (hf : Function.Injective f) (w : κ → ℝ) (hw : ∀ k, 0 ≤ w k)
    (c : ℝ) (hc : ∀ i, w (f i) = c) :
    Fintype.card ι * c ≤ ∑ k, w k := by
  classical
  have h : (∑ k ∈ univ.image f, w k) ≤ ∑ k, w k :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun k _ _ => hw k)
  rw [sum_image hf.injOn] at h
  simpa [hc] using h

def decay (a : ℝ) (i : ℕ) := exp (-(a * ((i : ℝ)+1)))

theorem card_product (n : ℕ) (a : ℝ) :
    Fintype.card (Nat.Partition n) * exp (-(a*n)) ≤
      ∏ i ∈ range n, ∑ j ∈ range (n+1), decay a i ^ j := by
  let w (i : Fin n) (j : Fin (n+1)) := decay a i ^ j.val
  have hh :
      (∏ i ∈ range n, ∑ j ∈ range (n+1), decay a i ^ j) =
      ∏ i : Fin n, ∑ j : Fin (n+1), w i j := by
    simp only [w]
    rw [← Fin.prod_univ_eq_prod_range]
    apply prod_congr rfl
    exact fun i _ => (Fin.sum_univ_eq_sum_range _ _).symm
  rw [hh, Fintype.prod_sum]
  apply card_bound vector (vector_inj n)
  · intro x
    exact Finset.prod_nonneg fun i _ => pow_nonneg (exp_pos _).le _
  intro p
  simp only [w, decay, ← Real.exp_nat_mul, ← Real.exp_sum]
  have he : ∑ i : Fin n, ((vector p i).val : ℝ) * ((i.val : ℝ) + 1) = n := by
    exact_mod_cast vector_total p
  rw [← he, mul_sum, ← sum_neg_distrib]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

end
end SmalePugh.Proof.Fusion
end

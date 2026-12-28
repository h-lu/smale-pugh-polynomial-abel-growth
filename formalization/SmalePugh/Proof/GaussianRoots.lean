module

public import SmalePugh.Proof.GaussianSamples
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.Linarith

/-!
# Every root lies strictly in one prescribed interval and has multiplicity one
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Fusion
open SmalePugh.Support.Growth
@[expose] public section


open Polynomial

theorem alt_product {f : ℝ → ℝ} {z : ℕ → ℝ} {i : ℕ}
    (h : 0 < (-1:ℝ)^i * f (z i)) (h' : 0 < (-1:ℝ)^(i+1) * f (z (i+1))) :
    f (z i) * f (z (i+1)) < 0 := by
  have hh := mul_pos h h'
  rw [pow_succ, mul_mul_mul_comm, ← mul_assoc ((-1:ℝ)^i) ((-1:ℝ)^i) (-1), ← mul_pow] at hh
  simpa using hh

theorem alt_roots {N : ℕ} {f : ℝ → ℝ} {z : ℕ → ℝ} (hz : StrictMono z)
    (hf : ∀ i < N, ContinuousOn f (Icc (z i) (z (i+1))))
    (h : ∀ i ≤ N, 0 < (-1:ℝ)^i * f (z i)) :
    ∃ r : Fin N → ℝ, ∀ i, r i ∈ Ioo (z i.val) (z (i.val+1)) ∧ f (r i) = 0 := by
  apply Classical.axiomOfChoice (r := fun i : Fin N => fun x : ℝ => x ∈ Ioo (z i.val) (z (i.val+1)) ∧ f x = 0)
  intro i
  have hi := i.isLt
  have ha := alt_product (z := z) (i := i.val) (f := f) (h _ hi.le) (h _ hi)
  have hv := (hz (show i.val < i.val+1 by omega)).le
  rcases mul_neg_iff.mp ha with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact intermediate_value_Ioo' hv (hf _ hi) ⟨h₂,h₁⟩
  · exact intermediate_value_Ioo hv (hf _ hi) ⟨h₁,h₂⟩

theorem common_index {x : ℝ} {z : ℕ → ℝ} (hz : StrictMono z)
    {i j : ℕ} (hi : x ∈ Ioo (z i) (z (i+1))) (hj : x ∈ Ioo (z j) (z (j+1))) :
    i = j := by
  have h₁ := hz.lt_iff_lt.mp (hi.1.trans hj.2)
  have h₂ := hz.lt_iff_lt.mp (hj.1.trans hi.2)
  omega

theorem gaussian_degree (n : ℕ) : (gaussian n).natDegree ≤ 2^n-1 := by
  unfold gaussian
  apply natDegree_sum_le_of_forall_le
  intro i hi
  have := Finset.mem_range.mp hi
  exact natDegree_mul_le.trans (by simp; omega)

theorem roots_gaussian : GaussianRoots := by
  classical
  intro n
  let P := (gaussian n).map (algebraMap ℚ ℝ)
  have he : evalQ (gaussian n) = fun x => P.eval x :=
    funext fun x => eval₂_eq_eval_map _
  have ht : (0:ℕ) < 2^n := by positivity
  have hn : P ≠ 0 := by
    intro hh
    have h := gaussian_samples n 0 ht
    simp [he, hh] at h
  have hd : P.natDegree ≤ 2^n - 1 := natDegree_map_le.trans (gaussian_degree n)
  let z (j : ℕ) := (16:ℝ)^j
  have hz : StrictMono z := fun _ _ h => pow_lt_pow_right₀ (by norm_num) h
  have hs (j : ℕ) (hj : j ≤ 2^n-1) : 0 < (-1:ℝ)^j * P.eval (z j) := by
    simpa only [he,z] using gaussian_samples n j (by omega)
  obtain ⟨r,hr⟩ := alt_roots (N := 2^n-1) (f := fun x => P.eval x) hz
    (fun _ _ => (continuous_iff_continuousAt.mpr (fun a => (P.hasDerivAt a).continuousAt)).continuousOn) hs
  have hinj : Function.Injective r := by
    intro i j h
    exact Fin.ext (common_index hz (hr i).1 (h.symm ▸ (hr j).1))
  have hsub : Finset.univ.image r ⊆ P.roots.toFinset := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact Multiset.mem_toFinset.mpr ((mem_roots hn).mpr (hr i).2)
  have hc : (Finset.univ.image r).card = 2^n - 1 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hce := (P.card_roots').trans hd
  have ht := P.roots.toFinset_card_le
  have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
  have := Finset.card_le_card hsub
  have hnc : P.roots.toFinset.card = P.roots.card := by rw [← heq]; omega
  have hu (x : ℝ) : P.eval x = 0 ↔ x ∈ Finset.univ.image r := by
    rw [heq, Multiset.mem_toFinset, mem_roots hn]
    rfl
  refine ⟨gaussian_samples n, ?_, ?_, ?_⟩
  · intro j hj
    let i : Fin (2^n-1) := ⟨j,by omega⟩
    rw [he]
    refine ⟨r i, hr i, ?_⟩
    rintro x ⟨h₁,h₂⟩
    obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp ((hu x).mp h₂)
    exact congrArg r (Fin.ext (common_index hz (hr l).1 h₁))
  · rw [he]
    intro x hx
    constructor
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ((hu x).mp hx)
      exact lt_trans (pow_pos (show (0:ℝ) < 16 by norm_num) _) (hr i).1.1
    rw [P.deriv]
    intro hh
    have hlt := (one_lt_rootMultiplicity_iff_isRoot (t := x) hn).mpr ⟨hx,hh⟩
    rw [← count_roots] at hlt
    exact (Multiset.nodup_iff_count_le_one.mp
      (Multiset.toFinset_card_eq_card_iff_nodup.mp hnc) x).not_gt hlt
  · have hset : {x | evalQ (gaussian n) x = 0} = ↑(Finset.univ.image r) := by
      ext x
      rw [he]
      exact hu x
    rw [hset, Set.encard_coe_eq_coe_finsetCard, hc]

end
end SmalePugh.Proof.Fusion
end

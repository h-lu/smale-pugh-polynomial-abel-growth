module

public import SmalePugh.Proof.SiteLimits
import Mathlib.Tactic.Linarith

/-!
# Positive polynomial cutoffs with exact high-order contact at both endpoints
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Nodes
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Polynomial Finset

def bern (P : Polynomial ℝ) (m j : ℕ) :=
  P^j * (1-P)^(2*m-j) * ((2*m).choose j : ℕ)

def high (P : Polynomial ℝ) (m : ℕ) :=
  ∑ j ∈ range (2*m+1) with m ≤ j, bern P m j

def low (P : Polynomial ℝ) (m : ℕ) :=
  ∑ j ∈ range (2*m+1) with ¬ m ≤ j, bern P m j

variable {P : Polynomial ℝ} {m : ℕ} {t : ℝ}

theorem split_cut (P : Polynomial ℝ) (m : ℕ) : high P m + low P m = 1 := by
  rw [high,low,sum_filter_add_sum_filter_not]
  unfold bern
  rw [← add_pow,add_sub_cancel,one_pow]

theorem high_dvd (P : Polynomial ℝ) (m : ℕ) : P ^ m ∣ high P m := by
  apply Finset.dvd_sum
  intro j hj
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ (mem_filter.mp hj).2) _) _

theorem low_dvd (P : Polynomial ℝ) (m : ℕ) : (1-P)^m ∣ low P m := by
  apply Finset.dvd_sum
  intro j hj
  have hh := (mem_filter.mp hj).2
  unfold bern
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _) _

theorem one_sub_degree (P : Polynomial ℝ) : (1-P).natDegree ≤ P.natDegree :=
  (natDegree_sub_le _ _).trans (by simp)

theorem bern_degree (P : Polynomial ℝ) (m j : ℕ) (hj : j < 2*m+1) :
    (bern P m j).natDegree ≤ 2*m*P.natDegree := by
  unfold bern
  refine natDegree_mul_le.trans ?_
  rw [natDegree_natCast,add_zero]
  exact (natDegree_mul_le_of_le natDegree_pow_le
    (natDegree_pow_le.trans (Nat.mul_le_mul_left _ (one_sub_degree _)))).trans
      (by rw [← add_mul,Nat.add_sub_of_le (by omega : j ≤ 2*m)])

theorem high_degree (P : Polynomial ℝ) (m : ℕ) :
    (high P m).natDegree ≤ 2*m*P.natDegree :=
  natDegree_sum_le_of_forall_le _ _ fun _ hj =>
    bern_degree _ _ _ (mem_range.mp (mem_filter.mp hj).1)

theorem low_degree (P : Polynomial ℝ) (m : ℕ) :
    (low P m).natDegree ≤ 2*m*P.natDegree :=
  natDegree_sum_le_of_forall_le _ _ fun _ hj =>
    bern_degree _ _ _ (mem_range.mp (mem_filter.mp hj).1)

theorem bern_nonneg (h : P.eval t ∈ Set.Icc (0:ℝ) 1) (m j : ℕ) :
    0 ≤ (bern P m j).eval t := by
  simp only [bern,eval_mul,eval_natCast,eval_pow,eval_sub,eval_one]
  have hx := h.1
  have hy := sub_nonneg.mpr h.2
  positivity

theorem high_nonneg (h : P.eval t ∈ Set.Icc (0:ℝ) 1) (m : ℕ) : 0 ≤ (high P m).eval t := by
  rw [high,eval_finsetSum]
  exact sum_nonneg fun j _ => bern_nonneg h _ _

theorem low_nonneg (h : P.eval t ∈ Set.Icc (0:ℝ) 1) (m : ℕ) : 0 ≤ (low P m).eval t := by
  rw [low,eval_finsetSum]
  exact sum_nonneg fun j _ => bern_nonneg h _ _

theorem high_pos (h : P.eval t ∈ Set.Icc (0:ℝ) 1) (hp : 0 < P.eval t) (m : ℕ) :
    0 < (high P m).eval t := by
  rw [high,eval_finsetSum]
  apply sum_pos' (fun j _ => bern_nonneg h _ _)
  exact ⟨2*m,by simp; omega,by simp [bern,pow_pos hp]⟩

theorem low_pos (h : P.eval t ∈ Set.Icc (0:ℝ) 1) (hp : P.eval t < 1) (hm : 0 < m) :
    0 < (low P m).eval t := by
  rw [low,eval_finsetSum]
  apply sum_pos' (fun j _ => bern_nonneg h _ _)
  exact ⟨0,by simp [hm],by simp [bern,pow_pos (sub_pos.mpr hp)]⟩

end
end SmalePugh.Proof.Nodes
end

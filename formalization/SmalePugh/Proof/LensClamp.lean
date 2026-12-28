module

public import SmalePugh.Proof.LensWeights
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# A common Lipschitz bound for the weighted reciprocal equations

The auxiliary equation replaces a small denominator by a positive
constant. Its solutions agree with the required ones above this cutoff.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal
namespace SmalePugh.Proof.Lens
open Support Support.Lens Support.Planar
@[expose] public section

def clipped (p : Pair) (l α t y : ℝ) := target p true α 0 t (max y l)

variable {p : Pair} {α t l : ℝ}

theorem clipped_eq (p : Pair) (l α t y : ℝ) :
    clipped p l α t y = -(k t ^ α) * p.2.eval t - k t ^ (2*α) * p.1.eval t / max y l :=
  rfl

theorem frac_diff {l x y a : ℝ} (hl : 0 < l) (hx : l ≤ x) (hy : l ≤ y) :
    |a/x - a/y| ≤ |a|/(l*l) * |x-y| := by
  have hx' := hl.trans_le hx
  have hy' := hl.trans_le hy
  rw [show a/x-a/y = a/(x*y)*(y-x) by field_simp,abs_mul,abs_sub_comm y,
    abs_div,abs_of_pos (mul_pos hx' hy')]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos hl hl) (mul_le_mul hx hy hl.le hx'.le))
    (abs_nonneg _)

theorem abs_weight (p : Polynomial ℝ) (hα : 0 ≤ α) (ht : t ∈ Icc (0:ℝ) 1) :
    |k t ^ α * p.eval t| ≤ |p.eval t| := by
  rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg (k_nonneg ht) _)]
  exact mul_le_of_le_one_left (abs_nonneg _) (weight_le hα ht)

theorem clipped_regular (p : Pair) (hl : 0 < l) :
    ∃ K, ∀ α : ℝ, 0 ≤ α → Scalar.Regular (clipped p l α) 0 1 K := by
  obtain ⟨A,hA⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    p.1.continuous.continuousOn
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    p.2.continuous.continuousOn
  simp only [Real.norm_eq_abs] at hA hB
  refine ⟨(A/(l*l)).toNNReal,fun α hα =>
    ⟨?_,?_,(B+A/l).toNNReal,?_⟩⟩
  · intro t ht
    have h' := (abs_weight p.1 (mul_nonneg two_pos.le hα) ht).trans (hA t ht)
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,clipped_eq,clipped_eq,sub_sub_sub_cancel_left,abs_sub_comm]
    have hd : |max x l - max y l| ≤ dist x y := by
      simpa only [id_eq,Real.dist_eq,NNReal.coe_one,one_mul] using
        (LipschitzWith.id.max_const l).dist_le_mul x y
    exact (frac_diff hl (le_max_right x l) (le_max_right y l)).trans (mul_le_mul
      ((div_le_div_of_nonneg_right h' (mul_nonneg hl.le hl.le)).trans (Real.le_coe_toNNReal _))
      hd (abs_nonneg _) (NNReal.coe_nonneg _))
  · intro y
    exact ((((weight_cont hα).neg.mul p.2.continuous).sub
      (((weight_cont (mul_nonneg two_pos.le hα)).mul p.1.continuous).div_const _))).continuousOn
  · intro t ht x
    have hp := hl.trans_le (le_max_right x l)
    rw [Real.norm_eq_abs,clipped_eq]
    apply le_trans (abs_sub _ _)
    rw [neg_mul,abs_neg,abs_div,abs_of_pos hp]
    apply le_trans _ (Real.le_coe_toNNReal _)
    exact add_le_add ((abs_weight p.2 hα ht).trans (hB _ ht))
      ((div_le_div_of_nonneg_left (abs_nonneg _) hl (le_max_right _ _)).trans
        (div_le_div_of_nonneg_right
          ((abs_weight p.1 (mul_nonneg two_pos.le hα) ht).trans (hA _ ht)) hl.le))

theorem clipped_defect (p : Pair) (hl : 0 < l) (hα : 0 ≤ α) (ht : t ∈ Icc (0:ℝ) 1)
    {x : ℝ} (hx : l ≤ x) :
    |clipped p l α t x - reciprocal p t x| ≤ defect p l α t := by
  have h₁ := sub_nonneg.mpr (weight_le hα ht)
  have h₂ := sub_nonneg.mpr (weight_le (mul_nonneg two_pos.le hα) ht)
  rw [clipped_eq,max_eq_left hx,reciprocal,
    show -(k t ^ α)*p.2.eval t - k t ^ (2*α)*p.1.eval t/x -
      (-p.2.eval t - p.1.eval t/x) =
      (1-k t ^ α)*p.2.eval t + (1-k t ^ (2*α))*(p.1.eval t/x) by ring]
  apply le_trans (abs_add_le _ _)
  rw [abs_mul,abs_mul,abs_of_nonneg h₁,abs_of_nonneg h₂,abs_div,
    abs_of_pos (hl.trans_le hx)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (abs_nonneg _) hl hx) h₂)

end
end SmalePugh.Proof.Lens
end

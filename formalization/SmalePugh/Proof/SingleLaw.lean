module

public import SmalePugh.Proof.RationalLayer
import Mathlib.Tactic.Linarith

/-!
# The two single-profile changes of coordinates, including state derivatives
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Generic
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Real Polynomial Kinetics

variable {g H : Polynomial ℝ} {N a b z : ℝ} {Z : ℝ → ℝ}

theorem single_derivative (first : Bool) (H : Polynomial ℝ) (hn : 0 < N)
    {t : ℝ} (ht : 0 ≤ H.eval t) (hz : 0 < z) : deriv (singleX first H N t) z < 0 := by
  cases first
  · have hm := add_pos_of_pos_of_nonneg hz (sq_nonneg (H.eval t))
    have h := (((hasDerivAt_id' z).add_const (H.eval t ^ 2)).sqrt hm.ne').const_mul 2
    have hh := (h.inv (mul_pos (by norm_num) (sqrt_pos_of_pos hm)).ne').const_mul N
    have he : singleX false H N t =
        (fun u => N * (2 * √(u+H.eval t^2))⁻¹) := by ext; simp [singleX,div_eq_mul_inv]
    simp only [Pi.inv_apply] at hh
    rw [he,hh.deriv]
    exact mul_neg_of_pos_of_neg hn (div_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity))
      (by positivity))
  · have hm := add_pos_of_pos_of_nonneg hz ht
    have hh := (((hasDerivAt_id' z).add_const (H.eval t)).inv hm.ne').const_mul √N
    have he : singleX true H N t = (fun u => √N * (u+H.eval t)⁻¹) := by
      ext; simp [singleX,div_eq_mul_inv]
    simp only [Pi.inv_apply] at hh
    rw [he,hh.deriv]
    exact mul_neg_of_pos_of_neg (sqrt_pos_of_pos hn)
      (div_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos hm))

theorem single_squared (hn : 0 < N) (hh : ∀ t ∈ uIcc a b, 0 ≤ H.eval t)
    (h : Follows (singleF false g H N) a b z Z) (hp : ∀ t ∈ uIcc a b, 0 < Z t) :
    Solves (singlePair false g H N) a b (singleX false H N a z)
      (fun t => singleX false H N t (Z t)) := by
  let l := 2/N
  let P := C l * H
  have hl : 0 < l := by unfold l; positivity
  have h₁ (t : ℝ) (ht : t ∈ uIcc a b) : 0 ≤ P.eval t := by
    rw [show P = C l * H from rfl,eval_mul,eval_C]
    exact mul_nonneg hl.le (hh t ht)
  have he : Follows (kernelField false (speed (RationalPair g P) 1 l)
      (height (squares P) l)) a b z Z := by
    refine ⟨h.1,h.2.1,fun t ht => ?_⟩
    have hf : height (squares P) l t = H.eval t := by
      rw [height,squares,sqrt_sq (h₁ t ht)]
      simp [P,mul_div_cancel_left₀ _ hl.ne']
    rw [kernelField,hf,show speed (RationalPair g P) 1 l t = -N*g.eval t by
      simp [speed,RationalPair,l]; field_simp]
    exact h.2.2 t ht
  have hs := second_solution (U := squares P) (by simp [signs] : (1:ℝ) ∈ signs) hl (fun _ _ => sq_nonneg _)
    (fun t ht => (square_rate g P (h₁ t ht)).hasDerivWithinAt) he hp
  have hx : secondX (squares P) l 1 = singleX false H N := by
    ext t u
    have hq : (P.eval t)^2+l^2*u = l^2*(u+H.eval t^2) := by
      simp [P]; ring
    simp only [secondX,squares,hq,sqrt_mul (sq_nonneg _),sqrt_sq hl.le,
      singleX,Bool.false_eq_true,ite_false,l]
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
    ring
  rw [hx] at hs
  exact hs

theorem single_law : SingleLaw := by
  intro first g H N hn hh he
  refine ⟨fun z _ => by simp [singleX,he],fun a ha b hb z Z h hp =>
    ⟨?_,fun t ht => single_derivative first H hn (hh _ (uIcc_subset_Icc ha hb ht)) (hp t ht)⟩⟩
  cases first
  · exact single_squared hn (fun t ht => hh _ (uIcc_subset_Icc ha hb ht)) h hp
  · simpa [firstB,firstX,singlePair,singleX] using
      first_solution hn (show (1:ℝ) ∈ signs by simp [signs])
        (fun _ ht => hh _ (uIcc_subset_Icc ha hb ht)) h hp

end
end SmalePugh.Proof.Generic
end

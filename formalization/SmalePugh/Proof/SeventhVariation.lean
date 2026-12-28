module

public import SmalePugh.Proof.SeventhModel
import Mathlib.Tactic.Linarith

/-!
# A transverse family with prescribed lower coefficients at one
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Weight
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Cub Inverse Polynomial
open scoped ContDiff


def vary (u : Weights × ℝ) : Polynomial ℝ :=
  model7 u.2 + ∑ i : Fin 7, C (u.1 i)*(X-1)^i.val

theorem vary_zero (t : ℝ) : vary (0,t) = model7 t := by simp [vary]

theorem vary_taylor (u : Weights × ℝ) :
    taylor 1 (vary u) = X^8+C (1-u.2)*X^7 + ∑ i : Fin 7, C (u.1 i)*X^i.val := by
  simp only [vary,map_add,model_taylor,map_sum,taylor_mul,taylor_pow,taylor_C,
    map_sub,taylor_one,taylor_X,map_one,add_sub_cancel_right]

theorem vary_high (u : Weights × ℝ) {n : ℕ} (hn : 8 ≤ n) :
    (taylor 1 (vary u)).coeff n = if n = 8 then 1 else 0 := by
  rw [vary_taylor,coeff_add,coeff_add,coeff_X_pow,coeff_C_mul_X_pow,
    ite_eq_right (by omega : n ≠ 7),finsetSum_coeff,Finset.sum_eq_zero]
  · simp
  intro i _
  rw [coeff_C_mul_X_pow,ite_eq_right (by omega)]

theorem vary_shape (u : Weights × ℝ) : (vary u).natDegree = 8 ∧ (vary u).Monic := by
  have hd : (taylor 1 (vary u)).natDegree ≤ 8 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    rw [vary_high u hn.le,ite_eq_right hn.ne']
  have hl : (taylor 1 (vary u)).coeff 8 = 1 := vary_high u le_rfl
  have hd' := natDegree_eq_of_le_of_coeff_ne_zero hd (show _ ≠ 0 by rw [hl]; exact one_ne_zero)
  have hm := (monic_of_natDegree_le_of_coeff_eq_one 8 hd hl)
  rw [natDegree_taylor] at hd'
  exact ⟨hd',by rw [Monic,← leadingCoeff_taylor (r := 1)]; exact hm⟩

theorem vary_low (u : Weights × ℝ) (i : Fin 7) : (taylor 1 (vary u)).coeff i.val = u.1 i := by
  rw [vary_taylor,coeff_add,coeff_add,coeff_X_pow,ite_eq_right (by omega : i.val ≠ 8),
    coeff_C_mul_X_pow,ite_eq_right (by omega : i.val ≠ 7),zero_add,zero_add,
    finsetSum_coeff,Finset.sum_eq_single i]
  · rw [coeff_C_mul_X_pow,ite_eq_left rfl]
  · intro j _ hj
    rw [coeff_C_mul_X_pow,ite_eq_right (fun h => hj (Fin.ext h.symm))]
  simp

theorem vary_smooth (i : ℕ) : ContDiff ℝ ω (fun y => (vary y).coeff i) := by
  simp only [vary,model7,mul_sub,coeff_add,coeff_sub,coeff_mul_C,finsetSum_coeff,coeff_C_mul]
  fun_prop

theorem defect_smooth : ContDiff ℝ ω (fun y => defect (vary y)) := by
  have h₅ := vary_smooth 5
  have h₆ := vary_smooth 6
  have h₇ := vary_smooth 7
  unfold defect; fun_prop

theorem vary_free : ContDiff ℝ ω (fun y => independent (vary y)) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [independent] <;> exact vary_smooth _

theorem smooth_seven : ContDiff ℝ ω sevenTaylor := by
  apply contDiff_pi.mpr
  intro i
  have he : ∀ v, sevenTaylor v i = (taylor 1 (monic 1 1 v)).coeff i.val := by
    intro v; simp [sevenTaylor,taylor_apply]
  simp only [he,monic,phi,taylor_mul,map_add (taylor (1:ℝ)),taylor_pow,taylor_X,taylor_C,coeff_C_mul,
    coeff_add,coeff_C]
  by_cases hi : i.val = 0 <;> simp only [hi,ite_true,ite_false] <;> fun_prop

end
end SmalePugh.Proof.Weight
end

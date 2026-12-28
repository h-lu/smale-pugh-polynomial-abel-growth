module

public import SmalePugh.Proof.ShortFormula
import Mathlib.Tactic.Linarith

/-!
# Dominance of the central monomial at each positive sample
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Fusion
open SmalePugh.Support.Growth
@[expose] public section


open Finset Polynomial

def v (j i : ℕ) := (4:ℝ)^(2*j*i)/4^(i^2)
def signedTerm (j i : ℕ) := (-1:ℝ)^j * (-1:ℝ)^i * v j i

theorem v_pos (j i : ℕ) : 0 < v j i := by unfold v; positivity

theorem v_up {j i : ℕ} (hi : i < j) : 4 * v j i ≤ v j (i+1) := by
  unfold v
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), ← pow_succ',
    ← pow_add, ← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  nlinarith

theorem v_down {j i : ℕ} (hi : j ≤ i) : 4 * v j (i+1) ≤ v j i := by
  unfold v
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), ← pow_succ',
    ← pow_add, ← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  nlinarith

theorem eval_samples (n j : ℕ) : (-1:ℝ)^j * evalQ (gaussian n) (16^j) =
    ∑ i ∈ range (2^n), signedTerm j i := by
  change (-1:ℝ)^j * eval₂RingHom (algebraMap ℚ ℝ) (16^j) (gaussian n) = _
  rw [gaussian, map_sum, Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [coe_eval₂RingHom, eval₂_mul, eval₂_C, eval₂_X_pow, map_div₀,
    map_pow, map_neg, map_one, map_ofNat, signedTerm, v, pow_mul]
  rw [show (4:ℝ)^2 = 16 by norm_num]
  ring

theorem signed_lower (j i : ℕ) : -v j i ≤ signedTerm j i := by
  have hh : |signedTerm j i| = v j i := by
    simp [signedTerm, abs_mul, abs_pow, abs_of_pos (v_pos j i)]
  exact (abs_le.mp hh.le).1

theorem signed_center (j : ℕ) : signedTerm j j = v j j := by
  rw [signedTerm, ← mul_pow]; norm_num

theorem gaussian_samples (n j : ℕ) (hj : j < 2^n) :
    0 < (-1:ℝ)^j * evalQ (gaussian n) (16^j) := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show j+1 ≤ 2^n from hj)
  rw [eval_samples, hk, sum_range_add, sum_range_succ, signed_center]
  have hl : ∑ i ∈ range j, (v j i - v j (i+1)) ≤
      3 * ∑ i ∈ range j, signedTerm j i := by
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro i hi
    linarith [signed_lower j i, v_up (mem_range.mp hi)]
  have hr : ∑ i ∈ range k, (v j (j+(i+1)) - v j (j+i)) ≤
      3 * ∑ i ∈ range k, signedTerm j (j+1+i) := by
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro i _
    rw [← add_assoc, add_right_comm j i]
    have hd := v_down (Nat.le_add_right j i)
    rw [add_right_comm j i] at hd
    linarith [signed_lower j (j+1+i)]
  rw [sum_range_sub'] at hl
  rw [sum_range_sub (fun i => v j (j+i)), add_zero] at hr
  linarith [v_pos j j, v_pos j 0, v_pos j (j+k)]

end
end SmalePugh.Proof.Fusion
end

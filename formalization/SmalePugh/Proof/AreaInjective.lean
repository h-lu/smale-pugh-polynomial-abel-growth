module

public import SmalePugh.Proof.BetaRecurrence
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Linarith

/-!
# Injectivity of the area transform

After clearing the common denominator the vanishing moments give one
polynomial identity. At the successive nonpositive integers the upper
factors vanish in a triangular pattern. No lower factor can vanish
there, as the reciprocal of the height exponent is an integer.
-/

set_option autoImplicit false
noncomputable section
open Set Polynomial
namespace SmalePugh.Proof.Lens
open Support Support.Lens
@[expose] public section

namespace Moments

variable {l m n i : ℕ} {F : Polynomial ℝ}

def factor (l i k : ℕ) : Polynomial ℝ :=
  if k < i then X + C (k:ℝ)
  else C 4*(C ((l:ℝ)+1)*X+C (k:ℝ)+C (1/2))

def W (l m i : ℕ) := ∏ k ∈ Finset.range m, factor l i k

theorem factor_eval (l i k : ℕ) (x : ℝ) :
    (factor l i k).eval x = if k < i then up k x else down l k x := by
  unfold factor
  split <;> simp [up,down]

theorem step (l : ℕ) (hi : i < m) (x : ℝ) :
    down l i x * (W l m (i+1)).eval x = up i x * (W l m i).eval x := by
  have hh := Finset.mem_range.mpr hi
  unfold W
  rw [← Finset.mul_prod_erase _ (factor l (i+1)) hh,← Finset.mul_prod_erase _ (factor l i) hh]
  have he : (∏ k ∈ (Finset.range m).erase i, factor l (i+1) k) =
      ∏ k ∈ (Finset.range m).erase i, factor l i k := by
    apply Finset.prod_congr rfl
    intro k hk
    have hn := (Finset.mem_erase.mp hk).1
    unfold factor
    simp only [show k < i+1 ↔ k < i by omega]
  rw [he,eval_mul,eval_mul,factor_eval,factor_eval,ite_eq_left (Nat.lt_succ_self _),
    ite_eq_right (lt_irrefl _)]
  ring

theorem cleared (hl : 1 ≤ l) (hi : i ≤ m) (n : ℕ) :
    (W l m 0).eval (sample n)*M l n i = (W l m i).eval (sample n)*M l n 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hn : down l i (sample n) ≠ 0 := by unfold down sample; positivity
    apply mul_left_cancel₀ hn
    rw [mul_left_comm,recurrence hl,mul_left_comm,ih (by omega),← mul_assoc,← step l hi,
      mul_assoc]

def identityPoly (l : ℕ) (F : Polynomial ℝ) :=
  ∑ i ∈ Finset.range (F.natDegree+1), C (F.coeff i) * W l (F.natDegree+1) i

theorem identity_eval (l : ℕ) (F : Polynomial ℝ) (x : ℝ) :
    (identityPoly l F).eval x =
      ∑ i ∈ Finset.range (F.natDegree+1), F.coeff i*(W l (F.natDegree+1) i).eval x := by
  simp only [identityPoly,eval_finsetSum,eval_mul,eval_C]

theorem identity_zero (hl : 1 ≤ l)
    (h : ∀ b ∈ Ioo 0 (peak (l:ℝ)⁻¹), areaTransform (l:ℝ)⁻¹ F b = 0) :
    identityPoly l F = 0 := by
  have hi : Function.Injective sample := by
    intro a b hab
    unfold sample at hab
    exact Nat.cast_injective (add_right_cancel hab)
  apply eq_of_infinite_eval_eq
  refine (infinite_range_of_injective hi).mono ?_
  rintro _ ⟨n,rfl⟩
  change (identityPoly l F).eval (sample n) = (0 : Polynomial ℝ).eval (sample n)
  rw [identity_eval,eval_zero]
  apply mul_right_cancel₀ (M_pos l n 0).ne'
  rw [zero_mul,Finset.sum_mul]
  have he := congrArg ((W l (F.natDegree+1) 0).eval (sample n) * ·) (vanishing_sum hl h n)
  rw [mul_zero,Finset.mul_sum] at he
  refine Eq.trans ?_ he
  apply Finset.sum_congr rfl
  intro i hi
  rw [mul_assoc,← cleared hl (Finset.mem_range.mp hi).le,mul_left_comm]

theorem down_nonzero (l k i : ℕ) : down l k (-(i:ℝ)) ≠ 0 := by
  intro h
  have he : 2*(k:ℝ)+1 = 2*((l:ℝ)+1)*i := by unfold down at h; linarith
  have hn : 2*k+1 = 2*(l+1)*i := by exact_mod_cast he
  rw [mul_assoc] at hn
  omega

theorem W_nonzero (l m i : ℕ) : (W l m i).eval (-(i:ℝ)) ≠ 0 := by
  rw [W,eval_prod,Finset.prod_ne_zero_iff]
  intro k _
  rw [factor_eval]
  split
  next h =>
    have h' : (k:ℝ) < i := by exact_mod_cast h
    unfold up; linarith
  next => exact down_nonzero _ _ _

theorem W_zero (l : ℕ) {k : ℕ} (hi : i < m) (hk : i < k) :
    (W l m k).eval (-(i:ℝ)) = 0 := by
  rw [W,eval_prod]
  apply Finset.prod_eq_zero (Finset.mem_range.mpr hi)
  rw [factor_eval,ite_eq_left hk,up,neg_add_cancel]

theorem recover (h : identityPoly l F = 0) : F = 0 := by
  ext i
  rw [coeff_zero]
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rcases lt_or_ge F.natDegree i with h' | h'
    · exact coeff_eq_zero_of_natDegree_lt h'
    have hi := Nat.lt_succ_of_le h'
    have he := identity_eval l F (-(i:ℝ))
    rw [h,eval_zero,Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi)] at he
    · exact (mul_eq_zero.mp he.symm).resolve_right (W_nonzero _ _ _)
    intro k _ hk
    rcases lt_or_gt_of_ne hk with hk | hk
    · rw [ih k hk,zero_mul]
    rw [W_zero l hi hk,mul_zero]

end Moments

theorem areaInjective : AreaInjective := by
  intro l hl α F h
  exact Moments.recover (Moments.identity_zero hl h)

end
end SmalePugh.Proof.Lens
end

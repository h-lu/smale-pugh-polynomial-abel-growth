module

public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring

/-!
# Binomial interpolation at distinct exponents

A linear combination of the first N binomial polynomials vanishing
at N distinct integers is identically zero. Its values at 0,…,N−1
then recover every coefficient. Transposition matches the desired jets.
-/

set_option autoImplicit false
noncomputable section
open Polynomial Matrix
namespace SmalePugh.Proof.Compress
@[expose] public section

variable {N : ℕ} {a : Fin N → ℕ}

def binomialPoly (c : Fin N → ℝ) : Polynomial ℝ :=
  ∑ i, C (c i / i.val.factorial) * descPochhammer ℝ i.val

theorem binomialPoly_eval (c : Fin N → ℝ) (j : ℕ) :
    (binomialPoly c).eval (j : ℝ) = ∑ i, (j.choose i.val : ℝ)*c i := by
  rw [binomialPoly,eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_mul,eval_C,Nat.cast_choose_eq_descPochhammer_div]
  ring

theorem binomialPoly_degree (hN : 0 < N) (c : Fin N → ℝ) :
    (binomialPoly c).natDegree < N := by
  have h : (binomialPoly c).natDegree ≤ N-1 := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [descPochhammer_natDegree]
    omega
  omega

theorem binomialPoly_zero {c : Fin N → ℝ} (h : binomialPoly c = 0) : c = 0 := by
  have he (j : ℕ) (hj : j < N) : c ⟨j,hj⟩ = 0 := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      have hz := binomialPoly_eval c j
      rw [h,eval_zero,Finset.sum_eq_single_of_mem (⟨j,hj⟩ : Fin N) (Finset.mem_univ _)] at hz
      · simpa using hz.symm
      · intro i _ hine
        rcases lt_or_gt_of_ne (show i.val ≠ j from fun he => hine (Fin.ext he)) with hlt | hgt
        · rw [show c i = 0 from ih _ hlt i.isLt,mul_zero]
        · rw [Nat.choose_eq_zero_of_lt hgt,Nat.cast_zero,zero_mul]
  exact funext fun i => he i.val i.isLt

def pascal (a : Fin N → ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => ((a i).choose j.val : ℝ)

theorem pascal_unit (hN : 0 < N) (ha : Function.Injective a) : IsUnit (pascal a) := by
  apply mulVec_injective_iff_isUnit.mp
  intro c d he
  apply sub_eq_zero.mp
  apply binomialPoly_zero
  have hi : Function.Injective (fun i => (a i : ℝ)) := Nat.cast_injective.comp ha
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hi ?_
    (by rw [Fintype.card_fin]; exact binomialPoly_degree hN _)
  intro i
  rw [binomialPoly_eval]
  have hv : (pascal a).mulVec (c-d) = 0 := by rw [mulVec_sub,he,sub_self]
  exact congrFun hv i

theorem match_jet (ha : Function.Injective a) {b : ℕ} (hb : b < N) :
    ∃ (w : Fin N → ℝ) (R : Polynomial ℝ), ∀ x : ℝ,
      (∑ i, w i * (1+x)^(a i)) = x^b + x^N * R.eval x := by
  have hu := (isUnit_transpose (pascal a)).mpr (pascal_unit (Nat.zero_le b |>.trans_lt hb) ha)
  obtain ⟨w,hw⟩ := mulVec_surjective_iff_isUnit.mpr hu
    (fun i : Fin N => if i.val = b then 1 else 0)
  let P := ∑ i, C (w i) * (1 + X) ^ (a i)
  have hdiv : X^N ∣ (P - X^b) := by
    rw [X_pow_dvd_iff]
    intro j hj
    rw [coeff_sub,sub_eq_zero,coeff_X_pow]
    have h := congrFun hw ⟨j,hj⟩
    simp only [Matrix.mulVec,dotProduct,pascal,transpose_apply,of_apply] at h
    simpa only [P,finsetSum_coeff,coeff_C_mul,coeff_mul_C,coeff_one_add_X_pow,mul_comm] using h
  obtain ⟨R,hR⟩ := hdiv
  have he : P = X^b + X^N*R := sub_eq_iff_eq_add'.mp hR
  refine ⟨w,R,fun x => ?_⟩
  simpa only [P,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_add,eval_one,eval_X] using
    congrArg (Polynomial.eval x) he

end
end SmalePugh.Proof.Compress
end

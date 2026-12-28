module

public import SmalePugh.Proof.TrackElementary
import Mathlib.Tactic.Linarith

/-!
# Cardinal polynomials and limits of profiles under a vanishing time scale
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Kinetics
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Polynomial Finset

variable {ι : Type} [DecidableEq ι] [Fintype ι] {x : ι → ℝ} {i j : ι}

def rootsOn (x : ι → ℝ) (I : Finset ι) : Polynomial ℝ := ∏ j ∈ I, (X-C (x j))

def cardPoly (x : ι → ℝ) (i : ι) : Polynomial ℝ :=
  C (((rootsOn x (univ.erase i)).eval (x i))⁻¹) * rootsOn x (univ.erase i)

section
omit [DecidableEq ι] [Fintype ι]
@[simp] theorem rootsOn_degree (x : ι → ℝ) (I : Finset ι) :
    (rootsOn x I).natDegree = I.card := by
  rw [rootsOn,natDegree_prod _ _ (fun i _ => X_sub_C_ne_zero _)]
  simp

theorem rootsOn_ne (x : ι → ℝ) (I : Finset ι) : rootsOn x I ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ _ => X_sub_C_ne_zero _

theorem rootsOn_eval (x : ι → ℝ) (I : Finset ι) (v : ℝ) :
    (rootsOn x I).eval v = ∏ j ∈ I, (v-x j) := by
  simp [rootsOn,eval_prod]

theorem rootsOn_zero (x : ι → ℝ) {I : Finset ι} (hi : i ∈ I) :
    (rootsOn x I).eval (x i) = 0 := by
  rw [rootsOn_eval]
  exact prod_eq_zero hi (sub_self _)
end

theorem rootsOn_nonzero (hx : Function.Injective x) (i : ι) :
    (rootsOn x (univ.erase i)).eval (x i) ≠ 0 := by
  rw [rootsOn_eval]
  exact prod_ne_zero_iff.mpr fun _ hj => sub_ne_zero.mpr (hx.ne (mem_erase.mp hj).1.symm)

theorem cardPoly_degree (x : ι → ℝ) (i : ι) :
    (cardPoly x i).natDegree ≤ Fintype.card ι-1 := by
  apply (natDegree_C_mul_le _ _).trans
  rw [rootsOn_degree,card_erase_of_mem (mem_univ _),card_univ]

theorem cardPoly_self (hx : Function.Injective x) (i : ι) : (cardPoly x i).eval (x i) = 1 := by
  rw [cardPoly,eval_mul,eval_C,inv_mul_cancel₀ (rootsOn_nonzero hx i)]

theorem cardPoly_other (x : ι → ℝ) (h : i ≠ j) : (cardPoly x j).eval (x i) = 0 := by
  rw [cardPoly,eval_mul,rootsOn_zero x (mem_erase.mpr ⟨h,mem_univ _⟩),mul_zero]

theorem cardPoly_dvd (x : ι → ℝ) (h : i ≠ j) : (X-C (x i)) ∣ cardPoly x j :=
  dvd_iff_isRoot.mpr (cardPoly_other x h)

theorem cardPoly_lower (hx : Function.Injective x) (i : ι) {r : ℝ} (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v : ℝ, (∀ j, j ≠ i → r ≤ |v-x j|) → δ ≤ |(cardPoly x i).eval v| := by
  refine ⟨|((rootsOn x (univ.erase i)).eval (x i))⁻¹| * ∏ _j ∈ univ.erase i, r,
    mul_pos (abs_pos.mpr (inv_ne_zero (rootsOn_nonzero hx i))) (prod_pos fun _ _ => hr),
    fun v hv => ?_⟩
  rw [cardPoly,eval_mul,eval_C,abs_mul,rootsOn_eval x _ v,Finset.abs_prod]
  exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => hr.le)
    (fun _ hj => hv _ (mem_erase.mp hj).1)) (abs_nonneg _)

section
variable {α : Type} {l : Filter α} {q : ℕ} {u v : α → ℝ} {w : ℝ}

theorem damped_eval (hu : Tendsto u l (𝓝 0)) (hv : Tendsto v l (𝓝 w))
    {P : Polynomial ℝ} (hp : P.natDegree < q) :
    Tendsto (fun i => u i ^ q * P.eval (v i / u i)) l (𝓝 0) := by
  simp only [eval_eq_sum,Polynomial.sum_def,Finset.mul_sum]
  rw [show (0:ℝ) = ∑ _j ∈ P.support, (0:ℝ) from (sum_const_zero).symm]
  apply tendsto_finsetSum
  intro j hj
  have hk := (le_natDegree_of_mem_supp j hj).trans_lt hp
  have h := (hu.pow (q-j)).mul ((hv.pow j).const_mul (P.coeff j))
  rw [zero_pow (by omega),zero_mul] at h
  apply h.congr
  intro i
  by_cases he : u i = 0
  · simp [he,zero_pow (show q-j ≠ 0 by omega),zero_pow (show q ≠ 0 by omega)]
  rw [div_pow,pow_sub₀ _ he hk.le]
  ring
end

end
end SmalePugh.Proof.Kinetics
end

module

public import SmalePugh.Proof.LevelBeta
import Mathlib.Tactic.Linarith

/-!
# The top degree detected by the last denominator
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Scales
open SmalePugh.Support
@[expose] public section


open Polynomial Support.Moments

variable {l m n i : ℕ} {F : Polynomial ℝ}

def factor (l i k : ℕ) : Polynomial ℝ :=
  if k < i then C (l:ℝ)*X+C (k:ℝ)+1
  else (C (l:ℝ)+1)*X+C (k:ℝ)+2

def num (l m i : ℕ) := ∏ k ∈ Finset.range m, factor l i k

theorem factor_eval (l i k : ℕ) (x : ℝ) :
    (factor l i k).eval x = if k < i then up l k x else down l k x := by
  unfold factor
  split <;> simp [up,down]

theorem step (l : ℕ) (hi : i < m) (x : ℝ) :
    down l i x * (num l m (i+1)).eval x = up l i x * (num l m i).eval x := by
  have hh := Finset.mem_range.mpr hi
  unfold num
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

theorem cleared (hi : i ≤ m) (n : ℕ) :
    (num l m 0).eval (n:ℝ)*B l n i = (num l m i).eval (n:ℝ)*B l n 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hn : down l i n ≠ 0 := by unfold down; positivity
    apply mul_left_cancel₀ hn
    rw [mul_left_comm,recurrence,mul_left_comm,ih (by omega),← mul_assoc,← step l hi,
      mul_assoc]


def identityPoly (l : ℕ) (F : Polynomial ℝ) :=
  ∑ i ∈ Finset.range (F.natDegree+1), C (F.coeff i) * num l F.natDegree i

theorem identity_eval (l : ℕ) (F : Polynomial ℝ) (x : ℝ) :
    (identityPoly l F).eval x =
      ∑ i ∈ Finset.range (F.natDegree+1), F.coeff i*(num l F.natDegree i).eval x := by
  simp only [identityPoly,eval_finsetSum,eval_mul,eval_C]

theorem identity_zero (h : ∀ j : ℕ, beta (l+1) (2*j+4) F = 0) :
    identityPoly l F = 0 := by
  have hi : Function.Injective (fun n : ℕ => ((2*n+4:ℕ):ℝ)) := by
    intro a b hab
    have : 2*a+4 = 2*b+4 := Nat.cast_injective (R := ℝ) hab
    omega
  apply eq_of_infinite_eval_eq
  refine (infinite_range_of_injective hi).mono ?_
  rintro _ ⟨n,rfl⟩
  change (identityPoly l F).eval ↑(2*n+4) = (0 : Polynomial ℝ).eval ↑(2*n+4)
  rw [identity_eval,eval_zero]
  apply mul_right_cancel₀ (B_pos l (2*n+4) 0).ne'
  rw [zero_mul,Finset.sum_mul]
  have he := congrArg ((num l F.natDegree 0).eval ↑(2*n+4) * ·)
    ((beta_sum l (2*n+4) F).trans (h n))
  rw [mul_zero,Finset.mul_sum] at he
  refine Eq.trans ?_ he
  apply Finset.sum_congr rfl
  intro i hi
  rw [mul_assoc,← cleared (Nat.le_of_lt_succ (Finset.mem_range.mp hi)),mul_left_comm]

def last (l m : ℕ) : ℝ := -((m:ℝ)+1)/(l+1:ℝ)

theorem last_top (hn : ¬ (l+1) ∣ m+1) :
    (num l m m).eval (last l m) ≠ 0 := by
  rw [num,eval_prod,Finset.prod_ne_zero_iff]
  intro k hk
  rw [factor_eval,ite_eq_left (Finset.mem_range.mp hk)]
  intro he
  unfold up last at he
  field_simp at he
  have h : (m:ℝ)+1+((l:ℝ)+1)*k = ((l:ℝ)+1)*m := by linarith
  have hd : m+1+(l+1)*k = (l+1)*m := by exact_mod_cast h
  apply hn
  exact (Nat.dvd_add_iff_left (dvd_mul_right (l+1) k)).mpr (hd.symm ▸ dvd_mul_right _ _)

theorem last_other (l : ℕ) (hi : i < m) : (num l m i).eval (last l m) = 0 := by
  obtain _ | m := m
  · omega
  rw [num,eval_prod]
  apply Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_succ_self m))
  rw [factor_eval,ite_eq_right (show ¬ m < i by omega)]
  unfold down last
  rw [Nat.cast_succ]
  field_simp
  ring

theorem degree_divides (hf : F ≠ 0) (h : ∀ j : ℕ, beta (l+1) (2*j+4) F = 0) :
    (l+1) ∣ F.natDegree+1 := by
  by_contra hn
  have he := identity_eval l F (last l F.natDegree)
  rw [identity_zero h,eval_zero,Finset.sum_eq_single_of_mem F.natDegree
    (Finset.mem_range.mpr (Nat.lt_succ_self _))] at he
  · exact mul_ne_zero (leadingCoeff_ne_zero.mpr hf) (last_top hn) he.symm
  intro i hi hh
  have := Finset.mem_range.mp hi
  rw [last_other l (show i < F.natDegree by omega),mul_zero]

end
end SmalePugh.Proof.Scales
end

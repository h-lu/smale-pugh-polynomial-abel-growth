module

public import SmalePugh.Support.Words
import Mathlib.Tactic.Linarith
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.GCD.BigOperators

/-!
# Expressing the exponents as sums of fractions with small denominators
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Fusion
open SmalePugh.Support.Growth
@[expose] public section


open Finset

variable {h : ℕ} {p : Fin h → ℕ}

def weightAt (p : Fin h → ℕ) (i : Fin h) := ∏ j ∈ univ.erase i, p j

def digitSum (p : Fin h → ℕ) (d : ∀ i, Fin (p i)) := ∑ i, (d i).val * weightAt p i

theorem digit_mod (p : Fin h → ℕ) (d : ∀ i, Fin (p i)) (i : Fin h) :
    digitSum p d ≡ (d i).val * weightAt p i [MOD p i] := by
  rw [digitSum,← add_sum_erase _ _ (mem_univ i),Nat.add_modEq_left_iff]
  apply dvd_sum
  intro j hj
  apply dvd_mul_of_dvd_right
  exact dvd_prod_of_mem p (mem_erase.mpr ⟨(mem_erase.mp hj).1.symm,mem_univ _⟩)

theorem digit_hit (hp : ∀ i, 0 < p i) (hc : Pairwise (fun i j => Nat.Coprime (p i) (p j)))
    (a : ℕ) (ha : a < ∏ i, p i) :
    ∃ d : ∀ i, Fin (p i), digitSum p d % (∏ i, p i) = a := by
  let g (d : ∀ i, Fin (p i)) : Fin (∏ i, p i) :=
    ⟨digitSum p d % (∏ i, p i), Nat.mod_lt _ (prod_pos fun i _ => hp i)⟩
  have hg : Function.Injective g := by
    intro d e he
    have H : digitSum p d ≡ digitSum p e [MOD (∏ i, p i)] := congrArg Fin.val he
    funext i
    apply Fin.ext
    have hd := ((digit_mod p d i).symm.trans
      (H.of_dvd (dvd_prod_of_mem p (mem_univ i)))).trans (digit_mod p e i)
    have hw : Nat.Coprime (p i) (weightAt p i) :=
      Nat.coprime_prod_right_iff.mpr fun _ hj => hc (mem_erase.mp hj).1.symm
    exact (hd.cancel_right_of_coprime hw).eq_of_lt_of_lt (d i).isLt (e i).isLt
  have hb := (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg,by simp [Fintype.card_pi]⟩
  obtain ⟨d,hd⟩ := hb.2 ⟨a,ha⟩
  exact ⟨d,congrArg Fin.val hd⟩

theorem digit_fractions (hh : 0 < h) (hp : ∀ i, 0 < p i)
    (hc : Pairwise (fun i j => Nat.Coprime (p i) (p j)))
    (a : ℕ) (ha : a < ∏ i, p i) :
    ∃ (d : ∀ i, Fin (p i)) (w : ℕ), w < h ∧
      (∑ i, ((d i).val : ℝ) / p i) = a / ((∏ i, p i : ℕ) : ℝ) + w := by
  let := NeZero.mk hh.ne'
  let P := ∏ i, p i
  have hP : 0 < (P:ℝ) := Nat.cast_pos.mpr (prod_pos fun i _ => hp i)
  obtain ⟨d,hd⟩ := digit_hit hp hc a ha
  let w := digitSum p d / P
  have hsum : (∑ i, ((d i).val : ℝ) / p i) = a / (P:ℝ) + w := by
    have he : a + P*w = digitSum p d := by rw [← hd]; exact Nat.mod_add_div _ _
    have he' : (a:ℝ) + P*w = digitSum p d := by exact_mod_cast he
    apply mul_right_cancel₀ hP.ne'
    rw [add_mul,div_mul_cancel₀ _ hP.ne',mul_comm (w:ℝ),he',digitSum,Nat.cast_sum,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    have hi : 0 < (p i:ℝ) := Nat.cast_pos.mpr (hp i)
    have hk : (weightAt p i : ℝ)*p i = P :=
      by exact_mod_cast prod_erase_mul univ p (mem_univ i)
    rw [← hk,Nat.cast_mul]
    field_simp
  refine ⟨d,w,?_,hsum⟩
  have hm : (∑ i, ((d i).val : ℝ) / p i) < ∑ _ : Fin h, (1:ℝ) :=
    sum_lt_sum_of_nonempty univ_nonempty fun i _ =>
      (div_lt_one (Nat.cast_pos.mpr (hp i))).mpr (Nat.cast_lt.mpr (d i).isLt)
  simp only [hsum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hm
  exact Nat.cast_lt (α := ℝ) |>.mp (lt_of_le_of_lt (le_add_of_nonneg_left (by positivity)) hm)

end
end SmalePugh.Proof.Fusion
end

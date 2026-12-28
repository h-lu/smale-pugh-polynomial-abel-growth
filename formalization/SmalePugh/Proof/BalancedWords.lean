module

public import SmalePugh.Proof.WordProduct
public import SmalePugh.Proof.FormulaLevels
import Mathlib.Tactic.Linarith

/-!
# Balancing arbitrary power-of-two products of arithmetic subformulas
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Fusion
open SmalePugh.Support.Growth
@[expose] public section


open Polynomial

variable {first : Bool} {β : ℝ} {P m L R₀ J K : ℕ} {F G : Polynomial ℚ}

theorem R_pos {s : Shape} (hs : WellFormed s) : 0 < R s := by
  induction s with
  | nil => exact Nat.zero_lt_one
  | cons a s ih =>
    obtain ⟨e,he⟩ := (hs a (by simp)).2
    exact Nat.mul_pos (show 0 < a.2 by rw [he]; positivity) (ih fun x hx => hs x (by simp [hx]))

theorem Triple.scale (h : Triple first β P m L R₀ J F) (c : ℚ) :
    Triple first β P m L R₀ J (C c * F) := by
  intro ν hν
  apply rep_congr (rep_scale (h ν hν) (c:ℝ))
  intro z _
  simp only [encoded, evalQ, eval₂_mul, eval₂_C, eq_ratCast]
  ring

theorem Triple.add (h : Triple first β P m L R₀ J F) (k : Triple first β P m L R₀ K G) :
    Triple first β P m L R₀ (J+K) (F+G) := by
  intro ν hν
  apply rep_congr (rep_sum (h ν hν) (k ν hν))
  intro z _
  simp only [Pi.add_apply,encoded,evalQ,eval₂_add,mul_add]

theorem triple_sum (hl : 0 < L) (hr : 0 < R₀) (k : ℕ) (F : Fin k → Polynomial ℚ)
    (h : ∀ i, Triple first β P m L R₀ J (F i)) :
    Triple first β P m L R₀ (k*J) (∑ i, F i) := by
  induction k with
  | zero =>
    simp only [Finset.univ_eq_empty,Finset.sum_empty]
    intro ν _
    apply rep_congr (rep_zero _ _ _ (by positivity))
    intro z _
    simp [encoded,evalQ]
  | succ k ih =>
    rw [Fin.sum_univ_succ,Nat.succ_mul,Nat.add_comm]
    exact (h 0).add (ih _ (fun i => h i.succ))

def wordLength (L R₀ S₀ : ℕ) := S₀ * 2^(8*L*R₀)

theorem product_length (hl : 0 < L) (hr : 0 < R₀) (k : ℕ) :
    2^(2*L*R₀+3) * wordLength L R₀ k ≤ wordLength L (2*R₀) k := by
  unfold wordLength
  rw [mul_left_comm,← pow_add]
  have h : 0 < L*R₀ := by positivity
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by nlinarith))

theorem triple_product (hl : 0 < L) (hr : 0 < R₀) {k : ℕ}
    (e : ℕ) (F : Fin (2^e) → Polynomial ℚ)
    (h : ∀ i, Triple first β P m L R₀ (wordLength L R₀ k) (F i)) :
    Triple first β P m L (2^e*R₀) (wordLength L (2^e*R₀) k) (∏ i, F i) := by
  induction e with
  | zero =>
    revert F
    rw [pow_zero,one_mul]
    intro F h
    rw [Fin.prod_univ_one]
    exact h 0
  | succ e ih =>
    have he : 2^(e+1) = 2^e+2^e := by ring
    revert F
    rw [he]
    intro F h
    rw [Fin.prod_univ_add,show (2^e+2^e)*R₀=2*(2^e*R₀) by ring]
    exact ((ih _ (fun i => h (Fin.castAdd _ i))).mul (ih _ (fun i => h (Fin.natAdd _ i)))).mono
      (product_length hl (by positivity) _)

theorem encode_tree (hel : ElementaryPowers) (first : Bool) {n h : ℕ} (hh : 0 < h)
    (hn : n ≤ h^2) {s : Shape} (hs : WellFormed s) (hf : Formula n s F) :
    Triple first (baseIndex first h) (common h) (cap h) (spanLength h)
      (R s) (wordLength (spanLength h) (R s) (S s)) F := by
  have hl : 0 < spanLength h := by unfold spanLength; omega
  induction s generalizing F with
  | nil =>
    rw [Formula] at hf
    obtain ⟨a,c,ha,rfl⟩ := hf
    intro ν hν
    simp only [R,S,List.map_nil,List.prod_nil,mul_one,wordLength,one_mul]
    refine rep_larger (mono_leaf hel first hh (ha.trans (common_big hh hn)) c hν) ?_ le_rfl
    rw [show 16 = 2^4 by rfl,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  | cons a s ih =>
    obtain ⟨k,r⟩ := a
    obtain ⟨_,e,he⟩ := hs (k,r) (by simp)
    have hs' : WellFormed s := fun x hx => hs x (by simp [hx])
    change r = 2^e at he
    subst r
    rw [Formula] at hf
    obtain ⟨c,g,hg,rfl⟩ := hf
    change Triple _ _ _ _ _ (2^e*R s) (wordLength _ (2^e*R s) (k*S s)) _
    rw [show wordLength (spanLength h) (2^e*R s) (k*S s) =
      k*wordLength (spanLength h) (2^e*R s) (S s) from mul_assoc _ _ _]
    have hr := R_pos hs'
    exact triple_sum hl (by positivity) k _ fun i =>
      (triple_product hl hr e _ (fun j => ih hs' (hg i j))).scale _

end
end SmalePugh.Proof.Fusion
end

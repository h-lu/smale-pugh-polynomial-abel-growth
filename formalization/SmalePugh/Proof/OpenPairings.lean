module

public import SmalePugh.Proof.CrossingExpansion
import Mathlib.Tactic.Linarith

/-!
# Cutting the row at an open occurrence
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Fusion
open SmalePugh.Support.Growth
@[expose] public section


open Multiset

abbrev Ends := Multiset Part
abbrev Tokens := Multiset ℕ
abbrev Mark := ℕ ⊕ Corner

def weight : Mark → Mark → RatPoly
  | .inl _, .inl _ => 0
  | .inr x, .inr y => bond x y
  | .inl k, .inr x | .inr x, .inl k => if x.1 then mode k x.2 else 0

theorem weight_symm (x y : Mark) : weight x y = weight y x := by
  cases x <;> cases y <;> first | rfl | exact bond_symm _ _

def topEnd (x : Part) : Mark := .inr (false,x)
def botEnd (x : Part) : Mark := .inr (true,x)
def token (n : ℕ) : Mark := .inl n

def opened (A : Ends) (J : Tokens) (B : Ends) : RatPoly :=
  wick weight (A.map topEnd + J.map token + B.map botEnd)

theorem opened_initial (A B : Ends) :
    opened A 0 B = wick bond (A.map (Prod.mk false) + B.map (Prod.mk true)) := by
  have hh := wick_hom bond_symm weight_symm (Sum.inr : Corner → Mark) (RingHom.id RatPoly)
    (by intros; rfl) (A.map (Prod.mk false) + B.map (Prod.mk true))
  simp only [RingHom.id_apply, Multiset.map_add, Multiset.map_map] at hh
  rw [opened, Multiset.map_zero, add_zero]
  exact hh.symm

theorem opened_part (x : Part) (A : Ends) (J : Tokens) (B : Ends) :
    opened (x ::ₘ A) J B =
      draw A (fun y r => along x y * opened r J B) +
      draw B (fun y r => across x y * opened A J r) := by
  unfold opened
  rw [map_cons, cons_add, cons_add, wick_cons weight_symm, draw_add, draw_add,
      draw_map, draw_map, draw_map]
  simp only [topEnd, botEnd, token, weight, bond, ↓reduceIte, Bool.false_eq_true,
    zero_mul, draw_zero, add_zero]

theorem opened_token (k : ℕ) (A : Ends) (J : Tokens) (B : Ends) :
    opened A (k ::ₘ J) B = draw B (fun y r => mode k y * opened A J r) := by
  unfold opened
  rw [map_cons, add_cons, cons_add, wick_cons weight_symm, draw_add, draw_add,
    draw_map, draw_map, draw_map]
  simp only [topEnd, botEnd, token, weight, ↓reduceIte, Bool.false_eq_true,
    zero_mul, draw_zero, zero_add]

theorem coeff_draw {α : Type} [DecidableEq α] (m : Multiset α)
    (f : α → Multiset α → RatPoly) (n : ℕ) :
    (draw m f).coeff n = draw m (fun x r => (f x r).coeff n) :=
  map_draw m f (Polynomial.lcoeff ℚ n)

theorem opened_cut (n : ℕ) (x : Part) (A : Ends) (J : Tokens) (B : Ends) :
    (opened (x ::ₘ A) J B).coeff n =
    (draw A (fun y r => along x y * opened r J B) +
      ∑ k ∈ Finset.range n, tone k * mode k x * opened A (k ::ₘ J) B).coeff n := by
  rw [opened_part, Polynomial.coeff_add, Polynomial.coeff_add]
  congr 1
  simp only [opened_token, mul_draw, sum_draw]
  rw [coeff_draw, coeff_draw]
  apply draw_congr
  intro y r _
  rw [across_coeff, Finset.sum_mul]
  simp only [mul_assoc]

end
end SmalePugh.Proof.Fusion
end

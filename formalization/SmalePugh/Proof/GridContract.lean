module

public import SmalePugh.Proof.GridLabels
import Mathlib.Tactic.Linarith

/-!
# Contraction after separating each pair of blocks and summing all assignments
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Fusion
open SmalePugh.Support.Growth
@[expose] public section


open Finset

variable {V K : Type} [Fintype V] [Fintype K] [DecidableEq V] [DecidableEq K]
variable (E : Weights V K) (D : V → Type) [∀ i, Fintype (D i)]
variable (F : (i : V) → D i → Polynomial ℚ)

abbrev LeftLabel (E : Weights V K) (D : V → Type) :=
  (e : Edge V K) → Nat.Partition (E e) → D e.1 → ℚ
abbrev RightLabel (E : Weights V K) (D : V → Type) :=
  (e : Edge V K) → Nat.Partition (E e) → D e.2.1 → ℚ

variable (L : LeftLabel E D) (R : RightLabel E D)

def localWeight (i : V) (ports : Ports E i) (x : D i) : ℚ :=
  (∏ j, ∏ k, L (i,j,k) (ports.1 j k) x) *
  (∏ j, ∏ k, R (j,i,k) (ports.2 j k) x)

def merged : Tables E := fun i a =>
  ∑ x : D i, Polynomial.C (localWeight E D L R i a x) * F i x

omit [DecidableEq V] [DecidableEq K] [∀ i, Fintype (D i)] in
theorem collect_weights (z : Assignment E) (x : (i : V) → D i) :
    (∏ e : Edge V K, L e (z e) (x e.1) * R e (z e) (x e.2.1)) =
    ∏ i, localWeight E D L R i (plug E z i) (x i) := by
  rw [prod_mul_distrib]
  simp only [Fintype.prod_prod_type, localWeight, plug, prod_mul_distrib]
  congr 1
  rw [Finset.prod_comm]

theorem contract :
    (∑ x : (i : V) → D i,
      Polynomial.C (∏ e : Edge V K, ∑ p : Nat.Partition (E e),
        L e p (x e.1) * R e p (x e.2.1)) * ∏ i, F i (x i)) =
      gridValue E (merged E D F L R) := by
  simp only [Fintype.prod_sum, map_sum, sum_mul, gridValue, merged]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  apply sum_congr rfl
  intro x _
  rw [collect_weights, prod_mul_distrib, map_prod]

theorem segregate {I : Edge V K → Type} [∀ e, Fintype (I e)]
    (U : (e : Edge V K) → I e → Nat.Partition (E e) → D e.1 → ℚ)
    (W : (e : Edge V K) → I e → Nat.Partition (E e) → D e.2.1 → ℚ) :
    (∑ x : (i : V) → D i,
      Polynomial.C (∏ e : Edge V K, ∑ j : I e, ∑ p : Nat.Partition (E e),
        U e j p (x e.1) * W e j p (x e.2.1)) * ∏ i, F i (x i)) =
      ∑ j : (e : Edge V K) → I e,
        gridValue E (merged E D F (fun e => U e (j e)) (fun e => W e (j e))) := by
  simp_rw [← contract]
  conv_lhs =>
    enter [2,x]
    rw [Fintype.prod_sum]
  simp only [map_sum, sum_mul]
  rw [sum_comm]

end
end SmalePugh.Proof.Fusion
end

module

public import SmalePugh.Proof.FormulaLevels
import Mathlib.Tactic.Linarith

/-!
# Cauchy–Schwarz bound for old end labels in each block
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Fusion
open SmalePugh.Support.Growth
@[expose] public section


open Real Finset
open Fintype (card)

theorem label_budget {I : Type} [Fintype I] (e : I → ℕ) {B : ℕ}
    (h : ∑ i, e i ≤ B) :
    (∏ i, (card (Nat.Partition (e i)) : ℝ)) ≤
      exp (18 * √((card I : ℝ)*B)) := by
  apply (prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => part_cost (e i))).trans
  rw [← exp_sum, ← mul_sum, exp_le_exp]
  gcongr
  rw [le_sqrt (by positivity) (by positivity)]
  have hx := sum_mul_sq_le_sq_mul_sq univ (fun _ : I => (1:ℝ)) (fun i => √(e i))
  simp only [one_pow, one_mul, Real.sq_sqrt (Nat.cast_nonneg _),
    sum_const, card_univ, nsmul_eq_mul, mul_one] at hx
  apply hx.trans
  gcongr
  exact_mod_cast h

theorem uniform_product {I : Type} [Fintype I] (f : I → ℕ) {B : ℕ}
    (h : ∀ i, f i ≤ B) : ∏ i, f i ≤ B ^ card I := by
  simpa using prod_le_prod₀ (s := univ) (f := f) (g := fun _ => B)
    (fun _ _ => Nat.zero_le _) (fun i _ => h i)

variable {V K Q P : Type} [Fintype V] [Fintype K] [Fintype Q] [Fintype P]
    [DecidableEq V] [DecidableEq K] [DecidableEq Q] [DecidableEq P]

omit [DecidableEq V] [DecidableEq K] in
theorem energy_single (E : Weights V K) (e : Edge V K) : E e ≤ energy E :=
  single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ e)

theorem label_size (E : Weights V K) {B : ℕ} (h : energy E ≤ B) :
    (card (Assignment E) : ℝ) ≤ exp (18 * √((card (Edge V K) : ℝ)*B)) := by
  rw [Fintype.card_pi, Nat.cast_prod]
  exact label_budget E h

omit [DecidableEq V] [DecidableEq K] in
theorem total_choices (E : Weights V K) {B : ℕ} (h : energy E ≤ B)
    (H : Q × Q ≃ V) (L : Bool × P ≃ K) :
    card (Selection H L E) ≤ (2*B+1)^card (Panel Q P) := by
  rw [Fintype.card_pi]
  apply uniform_product
  intro r
  rw [Fintype.card_fin]
  have hr : combined H L E r ≤ B := by
    rw [← combined_sum H L E] at h
    exact le_trans (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ r)) h
  omega

theorem pick_size (N : Weights Q (Links Q P)) {B : ℕ} (h : energy N ≤ B) :
    card (Pick N) ≤ (2*B+1)^(2 * card (Panel Q P)) := by
  rw [Fintype.card_pi, pow_mul]
  apply uniform_product
  intro r
  rw [Fintype.card_prod, Fintype.card_fin, sq]
  have hr := (energy_single N r).trans h
  exact Nat.mul_le_mul (by omega) (by omega)

def incoming (E : Weights V K) (H : Q × Q ≃ V) (i : Q) (w : Q × V × K) :=
  E (w.2.1,H (i,w.1),w.2.2)
def outgoing (E : Weights V K) (H : Q × Q ≃ V) (i : Q) (w : Q × V × K) :=
  E (H (i,w.1),w.2.1,w.2.2)

omit [DecidableEq V] [DecidableEq K] [DecidableEq Q] in
theorem block_energy (E : Weights V K) (H : Q × Q ≃ V) (i : Q) :
    (∑ w, incoming E H i w) ≤ energy E ∧ (∑ w, outgoing E H i w) ≤ energy E := by
  have hb (f : V → ℕ) : (∑ j, f (H (i,j))) ≤ ∑ v, f v := by
    rw [← H.sum_comp f, Fintype.sum_prod_type]
    exact single_le_sum (f := fun x => ∑ j, f (H (x,j))) (fun _ _ => Nat.zero_le _) (mem_univ i)
  unfold incoming outgoing energy
  simp only [Fintype.sum_prod_type]
  constructor
  · rw [sum_comm (f := fun i j => ∑ k, E (i,j,k))]
    exact hb (fun v => ∑ u, ∑ k, E (u,v,k))
  exact hb (fun v => ∑ u, ∑ k, E (v,u,k))

theorem block_size (E : Weights V K) {B : ℕ} (h : energy E ≤ B)
    (H : Q × Q ≃ V) (i : Q) :
    (card (Block H E i) : ℝ) ≤ exp (36 * √((card (Q × V × K):ℝ)*B)) := by
  have hb := block_energy E H i
  have hl := label_budget (incoming E H i) (hb.1.trans h)
  have hr := label_budget (outgoing E H i) (hb.2.trans h)
  rw [show (36:ℝ) = 18 + 18 by norm_num, add_mul, exp_add]
  simp only [Block, Ports, Fintype.card_pi, Fintype.card_prod, Nat.cast_prod,
    Nat.cast_mul, prod_mul_distrib]
  simp only [incoming, outgoing, Fintype.prod_prod_type, Fintype.card_prod, Nat.cast_mul] at hl hr
  exact mul_le_mul hr hl (by positivity) (by positivity)

end
end SmalePugh.Proof.Fusion
end

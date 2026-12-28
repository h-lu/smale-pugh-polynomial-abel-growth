module

public import SmalePugh.Proof.GridPrices
import Mathlib.Tactic.Linarith

/-!
# Uniform formula layers for blocks and for the global sum
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Fusion
open SmalePugh.Support.Growth
@[expose] public section


open Fintype (card)
open Real

def radix (b B : ℕ) := ⌊exp (36 * √((b:ℝ)*B))⌋₊

theorem radix_pos (b B : ℕ) : 1 ≤ radix b B :=
  (Nat.one_le_floor_iff _).mpr (Real.one_le_exp_iff.mpr (by positivity))

theorem log_radix (b B : ℕ) :
    Real.log (radix b B) ≤ 36 * √((b:ℝ)*B) := by
  rw [Real.log_le_iff_le_exp (Nat.cast_pos.mpr (radix_pos _ _))]
  exact Nat.floor_le (by positivity)

def addWidth (m B : ℕ) (s : Shape) : Shape :=
  ((2*B+1)^m,1) :: ((2*B+1)^(2*m),1) :: s

theorem addWidth_well (m B : ℕ) {s : Shape} (h : WellFormed s) :
    WellFormed (addWidth m B s) :=
  well_cons (by apply Nat.one_le_pow; omega) ⟨0,rfl⟩ (well_cons (by apply Nat.one_le_pow; omega) ⟨0,rfl⟩ h)

theorem log_addWidth (m B : ℕ) {s : Shape} (h : WellFormed s) :
    log (S (addWidth m B s)) = log (S s) + 3*m*log (2*B+1) := by
  have hp : (S s : ℝ) ≠ 0 := (Nat.cast_pos.mpr (S_pos h)).ne'
  change log (((2*B+1)^m * ((2*B+1)^(2*m)*(S s)) : ℕ) : ℝ) = _
  push_cast
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) hp, log_pow, log_pow]
  push_cast
  ring

theorem log_cons {k r : ℕ} {s : Shape} (hk : 1 ≤ k) (h : WellFormed s) :
    log (S ((k,r)::s)) = log (S s) + log k := by
  change log (((k * S s : ℕ)) : ℝ) = _
  rw [Nat.cast_mul, log_mul (Nat.cast_pos.mpr hk).ne' (Nat.cast_pos.mpr (S_pos h)).ne', add_comm]

def Handles (V K : Type) [Fintype V] [Fintype K] [DecidableEq V] [DecidableEq K]
    (n B : ℕ) (s t : Shape) : Prop :=
  ∀ (E : Weights V K), energy E ≤ B → ∀ F : Tables E,
  (∀ i x, Formula n s (F i x)) → Formula n t (gridValue E F)

variable {V K Q P : Type} [Fintype V] [Fintype K] [Fintype Q] [Fintype P]
    [DecidableEq V] [DecidableEq K] [DecidableEq Q] [DecidableEq P]
    {n B : ℕ} {s t : Shape}

theorem finish_grid (V K : Type) [Fintype V] [Fintype K] [DecidableEq V] [DecidableEq K]
    (n B : ℕ) (s : Shape) :
    Handles V K n B s ((radix (card (Edge V K)) B,card V)::s) := by
  intro E he F hf
  exact layer (I := Assignment E) (J := V)
    (Nat.le_floor ((label_size E he).trans (exp_le_exp.mpr (by gcongr; norm_num)))) rfl
    (fun _ => 1) (fun z i => F i (plug E z i)) (fun _ _ => hf _ _) (by simp [gridValue])

theorem layer_grid (H : Q × Q ≃ V) (L : Bool × P ≃ K)
    (h : Handles Q (Links Q P) n B ((radix (card (Q × V × K)) B,card Q) :: s) t) :
    Handles V K n B s (addWidth (card (Panel Q P)) B t) := by
  intro E he F hf
  apply layer_sum (total_choices E he H L) (term H L E F) _ (expand_grid H L E F)
  intro a
  obtain ⟨M, N, U, W, hN, ha⟩ := choose_direction H L E F a
  apply layer_sum (pick_size N (hN.trans he))
    (fun j => gridValue N (reduceTable E F M N U W j)) _ ha
  intro j
  apply h N (hN.trans he)
  intro i p
  apply layer (Nat.le_floor (block_size E he M i)) (J := Q) rfl
    (localWeight N (Block M E) (fun r => U r (j r)) (fun r => W r (j r)) i p)
    (fun x l => F (M (i,l)) (x l))
  · exact fun _ _ => hf _ _
  · rfl

end
end SmalePugh.Proof.Fusion
end

module

public import SmalePugh.Proof.GridExpansion
import Mathlib.Tactic.Linarith

/-!
# Either grouping gives a sum of grids with one shared partition per panel
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Fusion
open SmalePugh.Support.Growth
@[expose] public section


open Finset
variable {V K Q P : Type} (H : Q × Q ≃ V) (L : Bool × P ≃ K)
variable (E : Weights V K) (F : Tables E)


abbrev Top (M : Q × Q ≃ V) (E : Weights V K) (N : Weights Q (Links Q P)) :=
  (r : Panel Q P) → Side (N r) → Nat.Partition (N r) → Block M E r.1 → ℚ
abbrev Bottom (M : Q × Q ≃ V) (E : Weights V K) (N : Weights Q (Links Q P)) :=
  (r : Panel Q P) → Side (N r) → Nat.Partition (N r) → Block M E r.2.1 → ℚ
abbrev Pick (N : Weights Q (Links Q P)) := (r : Panel Q P) → Side (N r)

variable (s : Selection H L E)

def upperRow : Top H E (byRow H L E s) := fun r j p x =>
  rowIn (n := E (firstEdge H L r)) (m := E (secondEdge H L r)) _ j p
    ((x r.2.2.1).1 (H (r.2.1,r.2.2.2.1)) (L (false,r.2.2.2.2)))
    ((x r.2.2.2.1).1 (H (r.2.1,r.2.2.1)) (L (true,r.2.2.2.2)))

def lowerRow : Bottom H E (byRow H L E s) := fun r j p x =>
  rowOut (n := E (firstEdge H L r)) (m := E (secondEdge H L r)) _ j p
    ((x r.2.2.2.1).2 (H (r.1,r.2.2.1)) (L (false,r.2.2.2.2)))
    ((x r.2.2.1).2 (H (r.1,r.2.2.2.1)) (L (true,r.2.2.2.2)))

def upperCol : Top (transposed H) E (byCol H L E s) := fun r j p x =>
  colIn (n := E (firstEdge H L (transpose r))) (m := E (secondEdge H L (transpose r))) _ j p
    ((x r.2.2.1).1 (H (r.2.2.2.1,r.2.1)) (L (false,r.2.2.2.2)))
    ((x r.2.2.2.1).2 (H (r.2.2.1,r.2.1)) (L (true,r.2.2.2.2)))

def lowerCol : Bottom (transposed H) E (byCol H L E s) := fun r j p x =>
  colOut (n := E (firstEdge H L (transpose r))) (m := E (secondEdge H L (transpose r))) _ j p
    ((x r.2.2.2.1).2 (H (r.2.2.1,r.1)) (L (false,r.2.2.2.2)))
    ((x r.2.2.1).1 (H (r.2.2.2.1,r.1)) (L (true,r.2.2.2.2)))

variable [Fintype V] [Fintype K] [Fintype Q] [Fintype P]
variable [DecidableEq V] [DecidableEq K] [DecidableEq Q] [DecidableEq P]


def reduceTable (M : Q × Q ≃ V) (N : Weights Q (Links Q P))
    (U : Top M E N) (W : Bottom M E N) (j : Pick N) : Tables N :=
  merged N (Block M E) (blockTable M E F) (fun e => U e (j e)) (fun e => W e (j e))

theorem grouped (M : Q × Q ≃ V) (N : Weights Q (Links Q P))
    (U : Top M E N) (W : Bottom M E N) (perm : Panel Q P ≃ Panel Q P)
    (h : ∀ (x : States E) (r : Panel Q P),
      stripe H L E x (perm r) (s (perm r)) = ∑ j, ∑ p,
       U r j p (gather M E x r.1) * W r j p (gather M E x r.2.1)) :
    term H L E F s = ∑ j, gridValue N (reduceTable E F M N U W j) := by
  unfold term reduceTable
  rw [← segregate N (Block M E) (blockTable M E F) U W]
  apply Fintype.sum_equiv (gather M E)
  intro x
  rw [block_product M E, ← perm.prod_comp (fun r => stripe H L E x r (s r))]
  simp only [h]

theorem choose_direction :
    ∃ (M : Q × Q ≃ V) (N : Weights Q (Links Q P)) (U : Top M E N) (W : Bottom M E N),
      energy N ≤ energy E ∧
      term H L E F s = ∑ j, gridValue N (reduceTable E F M N U W j) := by
  rcases budget_choice H L E s with hr | hc
  · refine ⟨H, _, upperRow H L E s, lowerRow H L E s, hr, grouped H L E F s _ _ _ _
      (Equiv.refl _) ?_⟩
    intro x r
    exact cross_rows (source E x (firstEdge H L r)) (target E x (firstEdge H L r))
      (source E x (secondEdge H L r)) (target E x (secondEdge H L r)) (s r)
  · refine ⟨transposed H, _, upperCol H L E s, lowerCol H L E s, hc,
      grouped H L E F s _ _ _ _ transpose ?_⟩
    intro x r
    exact cross_cols (source E x (firstEdge H L (transpose r)))
      (target E x (firstEdge H L (transpose r))) (source E x (secondEdge H L (transpose r)))
      (target E x (secondEdge H L (transpose r))) (s (transpose r))
      (Nat.lt_succ_iff.mp (s (transpose r)).isLt)

end
end SmalePugh.Proof.Fusion
end

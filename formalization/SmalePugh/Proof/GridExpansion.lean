module

public import SmalePugh.Proof.GridGeometry
import Mathlib.Tactic.Linarith

/-!
# Expansion over all choices of crossing coefficients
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


def matchEdge (x : States E) (e : Edge V K) : ℚ :=
  delta (source E x e) (target E x e)

def stripe (x : States E) (r : Panel Q P) (t : Fin (2*combined H L E r+1)) : ℚ :=
  cross (source E x (firstEdge H L r)) (source E x (secondEdge H L r))
    (target E x (firstEdge H L r)) (target E x (secondEdge H L r)) t

theorem stripe_sum (x : States E) (r : Panel Q P) :
    matchEdge E x (firstEdge H L r) * matchEdge E x (secondEdge H L r) =
      ∑ t, stripe H L E x r t :=
  cross_identity _ _ _ _

variable [Fintype V] [Fintype K] [Fintype Q] [Fintype P]
variable [DecidableEq V] [DecidableEq K] [DecidableEq Q] [DecidableEq P]


omit [DecidableEq V] [DecidableEq K] in
theorem match_expansion (x : States E) :
    ∏ e, matchEdge E x e =
    ∑ s : Selection H L E, ∏ r, stripe H L E x r (s r) := by
  rw [← (wiring H L).prod_comp (matchEdge E x), Fintype.prod_prod_type,
    ← Fintype.prod_sum (stripe H L E x)]
  apply prod_congr rfl
  intro r _
  rw [Fintype.prod_bool, ← stripe_sum]
  exact mul_comm _ _

omit [DecidableEq P] [DecidableEq Q] in
theorem free_edges :
    gridValue E F =
      ∑ x : States E, Polynomial.C (∏ e, matchEdge E x e) * ∏ i, F i (x i) := by
  rw [sum_plug E]
  · simp [matchEdge, delta, plug, source, target, gridValue]
  intro x e he
  have hh : matchEdge E x e = 0 := ite_eq_right he
  rw [prod_eq_zero (mem_univ e) hh, map_zero, zero_mul]

def term (s : Selection H L E) : Polynomial ℚ :=
  ∑ x : States E, Polynomial.C (∏ r, stripe H L E x r (s r)) * ∏ i, F i (x i)

theorem expand_grid : gridValue E F = ∑ s : Selection H L E, term H L E F s := by
  rw [free_edges]
  simp_rw [match_expansion H L E, map_sum, sum_mul]
  rw [sum_comm]
  rfl

end
end SmalePugh.Proof.Fusion
end

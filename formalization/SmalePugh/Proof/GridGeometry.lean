module

public import SmalePugh.Proof.GridContract
public import SmalePugh.Proof.CrossingFactors
import Mathlib.Tactic.Linarith

/-!
# Grouping a square graph by either coordinate
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Fusion
open SmalePugh.Support.Growth
@[expose] public section


abbrev Links (Q P : Type) := Q × Q × P
abbrev Panel (Q P : Type) := Edge Q (Links Q P)

variable {V K Q P : Type} (H : Q × Q ≃ V) (L : Bool × P ≃ K)

def transposed : Q × Q ≃ V := (Equiv.prodComm Q Q).trans H

/-- Coordinates i,k,j,l,p. The first edge goes from (i,j) to (k,l),
the second from (i,l) to (k,j). -/
def firstEdge (r : Panel Q P) : Edge V K :=
  (H (r.1,r.2.2.1), H (r.2.1,r.2.2.2.1), L (false,r.2.2.2.2))
def secondEdge (r : Panel Q P) : Edge V K :=
  (H (r.1,r.2.2.2.1), H (r.2.1,r.2.2.1), L (true,r.2.2.2.2))

def transpose : Panel Q P ≃ Panel Q P where
  toFun r := (r.2.2.1,r.2.2.2.1,r.1,r.2.1,r.2.2.2.2)
  invFun r := (r.2.2.1,r.2.2.2.1,r.1,r.2.1,r.2.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def wiring : Panel Q P × Bool ≃ Edge V K where
  toFun z := if z.2 then secondEdge H L z.1 else firstEdge H L z.1
  invFun e :=
    let a := H.symm e.1
    let b := H.symm e.2.1
    let c := L.symm e.2.2
    if c.1 then ((a.1,b.1,b.2,a.2,c.2),true) else ((a.1,b.1,a.2,b.2,c.2),false)
  left_inv := by
    rintro ⟨r,_|_⟩ <;> simp [firstEdge, secondEdge]
  right_inv := by
    rintro ⟨i,j,k⟩
    obtain ⟨⟨b,p⟩,rfl⟩ := L.surjective k
    cases b <;> simp [firstEdge, secondEdge]

variable (E : Weights V K)

def combined (r : Panel Q P) := E (firstEdge H L r) + E (secondEdge H L r)
abbrev Selection := (r : Panel Q P) → Fin (2 * combined H L E r + 1)
def byRow (s : Selection H L E) : Weights Q (Links Q P) := fun r => (s r).val
def byCol (s : Selection H L E) : Weights Q (Links Q P) := fun r =>
  2 * combined H L E (transpose r) - (s (transpose r)).val

variable [Fintype V] [Fintype K] [Fintype Q] [Fintype P]

theorem combined_sum : ∑ r, combined H L E r = energy E := by
  rw [energy, ← (wiring H L).sum_comp E]
  conv_rhs => rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r _
  rw [Fintype.sum_bool]
  exact add_comm _ _

theorem budget_choice (s : Selection H L E) :
    energy (byRow H L E s) ≤ energy E ∨ energy (byCol H L E s) ≤ energy E := by
  have ht : energy (byRow H L E s) + energy (byCol H L E s) = 2*energy E := by
    conv_rhs => rw [← combined_sum H L, Finset.mul_sum]
    rw [energy, energy, ← (transpose (Q := Q) (P := P)).sum_comp (byCol H L E s),
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    exact Nat.add_sub_of_le (Nat.lt_succ_iff.mp (s r).isLt)
  omega

abbrev Block (H : Q × Q ≃ V) (E : Weights V K) (i : Q) :=
  (j : Q) → Ports E (H (i,j))

def gather : States E ≃ ((i : Q) → Block H E i) :=
  (Equiv.piCongrLeft (Ports E) H).symm.trans
    { toFun := fun x i j => x (i,j)
      invFun := fun x r => x r.1 r.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

def blockTable (F : Tables E) (i : Q) (x : Block H E i) : Polynomial ℚ :=
  ∏ j, F (H (i,j)) (x j)

omit [Fintype K] in
theorem block_product (F : Tables E) (x : States E) :
    ∏ i, F i (x i) = ∏ i, blockTable H E F i (gather H E x i) := by
  rw [← H.prod_comp (fun i => F i (x i)), Fintype.prod_prod_type]
  rfl

end
end SmalePugh.Proof.Fusion
end

module

public import SmalePugh.Proof.PartitionCoding
import Mathlib.Tactic.Linarith

/-!
# Contracting tables with outgoing messages fixed by each row
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Fusion
open SmalePugh.Support.Growth
@[expose] public section


open Finset

variable {V K : Type} [Fintype V] [Fintype K] [DecidableEq V] [DecidableEq K]
variable {D A : Type} [Fintype D] [Fintype A] [DecidableEq A]
    (send : V → D → V → K → A)
    (f : V → D → (V → K → A) → RatPoly)

def mail (x : V → D) (e : Edge V K) : A := send e.1 (x e.1) e.2.1 e.2.2

def tableSum (i : V) (z : Edge V K → A) (d : D) : RatPoly :=
  if (fun j k => z (i,j,k)) = send i d then f i d (fun j k => z (j,i,k)) else 0

omit [Fintype D] in
theorem mail_product (x : V → D) :
    ∑ z : Edge V K → A, ∏ i, tableSum send f i z (x i) =
      ∏ i, f i (x i) (fun j k => send j (x j) i k) := by
  rw [Fintype.sum_eq_single (mail send x)]
  · apply prod_congr rfl
    intro i _
    rw [tableSum, ite_eq_left (show (fun j k => mail send x (i,j,k)) = send i (x i) from rfl)]
    rfl
  intro z hz
  have hx : ∃ i, (fun j k => z (i,j,k)) ≠ send i (x i) := by
    by_contra! h
    apply hz
    apply funext
    rintro ⟨i,j,k⟩
    exact congrFun (congrFun (h i) j) k
  obtain ⟨i,hi⟩ := hx
  exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

theorem mail_sum :
    ∑ z : Edge V K → A, ∏ i, ∑ d, tableSum send f i z d =
      ∑ x : V → D, ∏ i, f i (x i) (fun j k => send j (x j) i k) := by
  simp only [Fintype.prod_sum]
  rw [sum_comm]
  apply sum_congr rfl
  exact fun x _ => mail_product send f x

variable {g w : ℕ}

def digitsCost (g w : ℕ) : Weights (Fin g) Bool := fun _ => partWeight g w

def packet (_i : Fin g) (x : Digits g (2^w)) (j : Fin g) (a : Bool) :
    Nat.Partition (partWeight g w) :=
  label ⟨digitsAt x (code j a), eval_width x (code_lt j a)⟩

def combinePackets (w : ℕ) (H : ℕ)
    (z : Fin g → Bool → Nat.Partition (partWeight g w)) (a : Bool) : ℕ :=
  (∑ j, readLabel (w := bitWidth g w) (z j a) * (2^w)^j.val) + H

theorem combinePackets_eq (H : ℕ) (x : ArrayOf g (2^w)) (i : Fin g) (a : Bool) :
    combinePackets w H (fun j => packet j (x j) i) a = combinedAt H x (code i a) := by
  simp only [combinePackets, packet, label_read, combinedAt]

end
end SmalePugh.Proof.Fusion
end

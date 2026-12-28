module

public import SmalePugh.Support.Growth
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith

/-!
# Parity on a subdivided cube and cancellation of codimension-two faces
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Cube
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Finset

abbrev Bit := ZMod 2
abbrev Grid (ι : Type) := ι → ℕ

variable {ι : Type} [DecidableEq ι]

theorem twice (v : Bit) : v + v = 0 := by
  rw [← two_mul,show (2:Bit) = 0 by decide,zero_mul]

theorem same_neg (v : Bit) : -v = v := neg_eq_of_add_eq_zero_right (twice v)

def move (i : ι) (m : ℕ) (x : Grid ι) : Grid ι :=
  fun j => if j = i then x j + m else x j

@[simp] theorem move_here (i : ι) (m : ℕ) (x : Grid ι) : move i m x i = x i + m :=
  ite_eq_left rfl

theorem move_other {i j : ι} (h : j ≠ i) (m : ℕ) (x : Grid ι) :
    move i m x j = x j := ite_eq_right h

@[simp] theorem move_zero (i : ι) (x : Grid ι) : move i 0 x = x := by ext; simp [move]

theorem move_add (i : ι) (m n : ℕ) (x : Grid ι) :
    move i n (move i m x) = move i (m+n) x := by
  ext j; by_cases h : j = i <;> simp [move,h,add_assoc]

theorem move_comm (i j : ι) (m n : ℕ) (x : Grid ι) :
    move i m (move j n x) = move j n (move i m x) := by
  ext k
  simp only [move]
  split_ifs <;> omega

abbrev Cochain (ι : Type) := Finset ι → Grid ι → Bit

def boundary (U : Cochain ι) : Cochain ι := fun S x =>
  ∑ i ∈ S, (U (S.erase i) (move i 1 x) - U (S.erase i) x)

theorem double_sum (S : Finset ι) (f : ι → ι → Bit) (he : ∀ i j, f i j = f j i) :
    ∑ i ∈ S, ∑ j ∈ S.erase i, f i j = 0 := by
  rw [← Finset.sum_sigma (σ := fun _ => ι) S (fun i => S.erase i) (fun p => f p.1 p.2)]
  refine Finset.sum_involution (fun p _ => ⟨p.2,p.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨i,j⟩ _
    exact (congrArg (f i j + ·) (he j i)).trans (twice _)
  · rintro ⟨i,j⟩ h _ e
    exact (mem_erase.mp (mem_sigma.mp h).2).1 (congrArg Sigma.fst e)
  · rintro ⟨i,j⟩ h
    obtain ⟨hi,hj⟩ := mem_sigma.mp h
    exact mem_sigma.mpr ⟨(mem_erase.mp hj).2,mem_erase.mpr ⟨(mem_erase.mp hj).1.symm,hi⟩⟩
  · rintro ⟨i,j⟩ _
    rfl

theorem boundary_twice (U : Cochain ι) (S : Finset ι) (x : Grid ι) :
    boundary (boundary U) S x = 0 := by
  simp only [boundary,← sum_sub_distrib]
  apply double_sum
  intro i j
  rw [erase_right_comm (s := S) (a := i) (b := j),move_comm i j 1 1]
  ring

def parity (f : ι → Grid ι → Bit) : List ι → Cochain ι
  | [] => fun _ _ => 1
  | i::L => boundary (fun S x => f i x * parity f L S x)

theorem parity_closed (f : ι → Grid ι → Bit) (L : List ι) (S : Finset ι) (x : Grid ι) :
    boundary (parity f L) S x = 0 := by
  cases L with
  | nil => simp [parity,boundary]
  | cons _ _ => exact boundary_twice _ _ _

end
end SmalePugh.Proof.Cube
end

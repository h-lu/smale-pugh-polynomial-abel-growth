module

public import SmalePugh.Proof.CubeFactors
import Mathlib.Tactic.Linarith

/-!
# Iterated finite sums of directional differences on a grid
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Cube
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Finset
variable {ι : Type} [DecidableEq ι] {N : ℕ} {L : List ι} {x : Grid ι}
  {i : ι} {f g : Grid ι → Bit}

def total (N : ℕ) : List ι → (Grid ι → Bit) → Grid ι → Bit
  | [], f, x => f x
  | i::L, f, x => ∑ m ∈ range N, total N L f (move i m x)

theorem total_zero (N : ℕ) (L : List ι) (x : Grid ι) :
    total N L (fun _ => 0) x = 0 := by
  induction L generalizing x with
  | nil => rfl
  | cons _ _ ih => simp [total,ih]

theorem total_congr (h : ∀ y : Grid ι, (∀ j ∉ L, y j = x j) → f y = g y) :
    total N L f x = total N L g x := by
  induction L generalizing x with
  | nil => exact h x (fun _ _ => rfl)
  | cons i L ih =>
    rw [total,total]
    apply sum_congr rfl
    intro m _
    apply ih
    intro y hy
    apply h
    intro j hj
    simp only [List.mem_cons,not_or] at hj
    exact (hy j hj.2).trans (move_other hj.1 _ _)

theorem total_sum (N : ℕ) (L : List ι) (x : Grid ι) (S : Finset ι)
    (f : ι → Grid ι → Bit) :
    total N L (fun y => ∑ i ∈ S, f i y) x = ∑ i ∈ S, total N L (f i) x := by
  induction L generalizing x with
  | nil => rfl
  | cons k L ih =>
    simp only [total,ih]
    rw [sum_comm]

theorem total_sub (N : ℕ) (L : List ι) (x : Grid ι) (f g : Grid ι → Bit) :
    total N L (fun y => f y - g y) x = total N L f x - total N L g x := by
  induction L generalizing x with
  | nil => rfl
  | cons _ _ ih => simp only [total,ih,sum_sub_distrib]

theorem total_move (N : ℕ) (L : List ι) (x : Grid ι) (f : Grid ι → Bit)
    (i : ι) (m : ℕ) :
    total N L (fun y => f (move i m y)) x = total N L f (move i m x) := by
  induction L generalizing x with
  | nil => rfl
  | cons k L ih =>
    simp only [total,ih]
    apply sum_congr rfl
    intro n _
    rw [move_comm i k m n]

theorem total_diff (hi : i ∈ L) (N : ℕ) (f : Grid ι → Bit) (x : Grid ι) :
    total N L (fun y => f (move i 1 y)-f y) x =
      total N (L.erase i) (fun y => f (move i N y)-f y) x := by
  induction L generalizing x with
  | nil => simp at hi
  | cons j L ih =>
    by_cases he : j = i
    · subst j
      rw [List.erase_cons_head,total]
      simp only [total_sub,total_move,move_add]
      simpa only [move_zero] using sum_range_sub (fun m => total N L f (move i m x)) N
    rw [List.erase_cons_tail (by simpa using he),total,total]
    exact sum_congr rfl fun _ _ => ih ((List.mem_cons.mp hi).resolve_left (Ne.symm he)) _

theorem total_boundary (U : Cochain ι) (N : ℕ) (L : List ι) (x : Grid ι) :
    total N L (boundary U L.toFinset) x =
      ∑ i ∈ L.toFinset, total N (L.erase i)
        (fun y => U (L.toFinset.erase i) (move i N y) - U (L.toFinset.erase i) y) x := by
  unfold boundary
  rw [total_sum]
  apply sum_congr rfl
  intro i hi
  exact total_diff (List.mem_toFinset.mp hi) N _ _

end
end SmalePugh.Proof.Cube
end

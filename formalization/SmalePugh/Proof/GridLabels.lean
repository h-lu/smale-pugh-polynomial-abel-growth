module

public import SmalePugh.Support.Formula
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Tactic.Linarith

/-!
# Edge labels and separate end labels on a finite directed graph
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Fusion
open SmalePugh.Support.Growth
@[expose] public section


open Finset

abbrev Edge (V K : Type) := V × V × K
abbrev Weights (V K : Type) := Edge V K → ℕ

variable {V K : Type} (E : Weights V K)

abbrev Assignment := (e : Edge V K) → Nat.Partition (E e)
abbrev Ports (i : V) :=
  ((j : V) → (k : K) → Nat.Partition (E (i,j,k))) ×
  ((j : V) → (k : K) → Nat.Partition (E (j,i,k)))
abbrev States := (i : V) → Ports E i
abbrev Tables := (i : V) → Ports E i → Polynomial ℚ

def plug (z : Assignment E) : States E := fun i =>
  (fun j k => z (i,j,k), fun j k => z (j,i,k))

def source (x : States E) (e : Edge V K) : Nat.Partition (E e) :=
  (x e.1).1 e.2.1 e.2.2
def target (x : States E) (e : Edge V K) : Nat.Partition (E e) :=
  (x e.2.1).2 e.1 e.2.2

theorem plug_injective : Function.Injective (plug E) := by
  intro x y h
  exact congrArg (source E) h

theorem plugged (x : States E) (h : ∀ e, source E x e = target E x e) :
    plug E (source E x) = x := by
  funext i
  apply Prod.ext
  · rfl
  exact funext fun j => funext fun k => h (j,i,k)

variable [Fintype V] [Fintype K] [DecidableEq V] [DecidableEq K]

def gridValue (F : Tables E) : Polynomial ℚ := ∑ z : Assignment E, ∏ i, F i (plug E z i)
def energy : ℕ := ∑ e, E e

theorem sum_plug (f : States E → Polynomial ℚ)
    (h : ∀ x e, source E x e ≠ target E x e → f x = 0) :
    (∑ x, f x) = ∑ z : Assignment E, f (plug E z) := by
  rw [← sum_image (f := f) (plug_injective E).injOn]
  symm
  apply sum_subset (subset_univ _)
  intro x _ hx
  by_contra hf
  exact hx (mem_image.mpr ⟨source E x, mem_univ _,
    plugged E x (fun e => Classical.byContradiction fun hn => hf (h x e hn))⟩)


end
end SmalePugh.Proof.Fusion
end

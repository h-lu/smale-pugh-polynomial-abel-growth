module

public import SmalePugh.Proof.CubeBoundary
import Mathlib.Tactic.Linarith

/-!
# A cube of odd parity has a change in every color
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Cube
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Finset
variable {ι : Type} [DecidableEq ι] {f : ι → Grid ι → Bit} {S : Finset ι}
  {x y : Grid ι} {i : ι} {L : List ι}

def Vertex (S : Finset ι) (x y : Grid ι) := ∀ j, y j = x j ∨ j ∈ S ∧ y j = x j + 1

omit [DecidableEq ι] in
theorem here (S : Finset ι) (x : Grid ι) : Vertex S x x := fun _ => Or.inl rfl

theorem Vertex.bottom (h : Vertex (S.erase i) x y) : Vertex S x y := by
  intro j
  rcases h j with h|⟨h,he⟩
  · exact Or.inl h
  exact Or.inr ⟨(mem_erase.mp h).2,he⟩

theorem Vertex.top (h : Vertex (S.erase i) (move i 1 x) y) (hi : i ∈ S) : Vertex S x y := by
  intro j
  by_cases he : j = i
  · subst j
    exact Or.inr ⟨hi,by simpa using h i⟩
  have hu := h j
  rw [move_other he] at hu
  rcases hu with hu|⟨hu,hk⟩
  · exact Or.inl hu
  exact Or.inr ⟨(mem_erase.mp hu).2,hk⟩

theorem front_factor {c : Bit} (h : ∀ y, Vertex S x y → f i y = c) :
    parity f (i::L) S x = 0 := by
  have he : parity f (i::L) S x = c * boundary (parity f L) S x := by
    rw [parity,boundary,boundary,Finset.mul_sum]
    apply sum_congr rfl
    intro j hj
    rw [h _ ((here (S.erase j) (move j 1 x)).top hj),h _ (here S x),mul_sub]
  rw [he,parity_closed,mul_zero]

theorem flat_zero {c : Bit} (hi : i ∈ L) (h : ∀ y, Vertex S x y → f i y = c) :
    parity f L S x = 0 := by
  induction L generalizing S x with
  | nil => simp at hi
  | cons j L ih =>
    rcases List.mem_cons.mp hi with rfl|hi
    · exact front_factor h
    rw [parity,boundary]
    apply sum_eq_zero
    intro k hk
    rw [ih (S := S.erase k) (x := x) hi (fun y h' => h y h'.bottom),
      ih (S := S.erase k) (x := move k 1 x) hi (fun y h' => h y (h'.top hk)),
      mul_zero,mul_zero,sub_self]

theorem parity_changes (h : parity f L S x ≠ 0) (hi : i ∈ L) :
    ∃ y, Vertex S x y ∧ f i y ≠ f i x := by
  by_contra! he
  exact h (flat_zero hi he)

def BoundaryData (N : ℕ) (f : ι → Grid ι → Bit) : Prop :=
  ∀ i x, (x i = 0 → f i x = 0) ∧ (x i = N → f i x = 1)

theorem face_zero {N : ℕ} (hf : BoundaryData N f) (hi : i ∈ L)
    (h : i ∉ S) (hx : x i = 0 ∨ x i = N) : parity f L S x = 0 := by
  have h₁ (y : Grid ι) (hy : Vertex S x y) : y i = x i :=
    (hy i).resolve_right (fun hu => h hu.1)
  rcases hx with hx|hx
  · exact flat_zero hi (fun y hy => (hf i y).1 ((h₁ y hy).trans hx))
  exact flat_zero hi (fun y hy => (hf i y).2 ((h₁ y hy).trans hx))

end
end SmalePugh.Proof.Cube
end

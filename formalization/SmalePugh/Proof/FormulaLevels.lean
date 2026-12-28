module

public import SmalePugh.Proof.GridMerge
public import SmalePugh.Proof.PartitionBound
import Mathlib.Tactic.Linarith

/-!
# Padding uniform layers without sharing subexpressions
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Fusion
open SmalePugh.Support.Growth
@[expose] public section


open Finset Polynomial

theorem well_cons {k r : ℕ} {s : Shape} (hk : 1 ≤ k) (hr : ∃ b : ℕ, r = 2^b)
    (hs : WellFormed s) : WellFormed ((k,r) :: s) := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl | ha
  · exact ⟨hk,hr⟩
  exact hs _ ha

theorem S_pos {s : Shape} (hs : WellFormed s) : 0 < S s := by
  induction s with
  | nil => exact Nat.zero_lt_one
  | cons a s ih => exact Nat.mul_pos (hs a (by simp)).1 (ih fun x hx => hs x (by simp [hx]))

theorem formula_zero (n : ℕ) (s : Shape) : Formula n s 0 := by
  induction s with
  | nil =>
    rw [Formula]
    exact ⟨0,0, pow_pos (by decide) _, by simp⟩
  | cons a s ih =>
    rw [Formula]
    exact ⟨0, fun _ _ => 0, fun _ _ => ih, by simp⟩

theorem layer {I J : Type} [Fintype I] [Fintype J] {k r n : ℕ} {s : Shape}
    {p : RatPoly} (hk : Fintype.card I ≤ k) (hr : Fintype.card J = r)
    (c : I → ℚ) (f : I → J → RatPoly)
    (hf : ∀ i j, Formula n s (f i j))
    (h : p = ∑ i, C (c i) * ∏ j, f i j) : Formula n ((k,r) :: s) p := by
  classical
  subst r
  rw [Formula]
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card I ≤ Fintype.card (Fin k) by simpa)
  let η := (Fintype.equivFin J).symm
  let a (u : Fin k) := if hu : ∃ i, ι i = u then c hu.choose else 0
  let g (u : Fin k) (v : Fin (Fintype.card J)) :=
    if hu : ∃ i, ι i = u then f hu.choose (η v) else 0
  refine ⟨a, g, ?_, h.trans ?_⟩
  · intro u v
    unfold g
    split
    · exact hf _ _
    exact formula_zero n s
  let q (u : Fin k) := C (a u) * ∏ v, g u v
  have he (i : I) : q (ι i) = C (c i) * ∏ j, f i j := by
    have hi : ∃ j, ι j = ι i := ⟨i,rfl⟩
    have he : hi.choose = i := ι.injective hi.choose_spec
    simp only [q, a, g, dite_eq_left hi, he]
    rw [η.prod_comp]
  conv_lhs =>
    enter [2,i]
    rw [← he]
  rw [← sum_image ι.injective.injOn]
  apply sum_subset (subset_univ _)
  intro u _ hu
  have hu' : ¬∃ j, ι j = u := by simpa using hu
  simp [q, a, hu']

theorem layer_sum {I : Type} [Fintype I] {k n : ℕ} {s : Shape} {p : RatPoly}
    (hk : Fintype.card I ≤ k) (f : I → RatPoly)
    (hf : ∀ i, Formula n s (f i)) (h : p = ∑ i, f i) :
    Formula n ((k,1) :: s) p := by
  exact layer hk (J := Unit) (by simp) (fun _ => 1) (fun i _ => f i)
    (fun i _ => hf i) (by simpa)

end
end SmalePugh.Proof.Fusion
end

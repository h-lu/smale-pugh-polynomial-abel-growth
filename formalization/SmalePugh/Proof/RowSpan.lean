module

public import SmalePugh.Proof.OpenPairings
import Mathlib.Tactic.Linarith

/-!
# Bounding the number of residual row functions by partitions
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Fusion
open SmalePugh.Support.Growth
@[expose] public section


open Multiset

/-- A prescribed common list of right factors. -/
def generated {ι : Type} [Fintype ι] (v : ι → Ends → ℚ) (g : Ends → ℚ) :=
  ∃ a : ι → ℚ, ∀ B, g B = ∑ i, a i * v i B

variable {ι : Type} [Fintype ι] {v : ι → Ends → ℚ} {g h : Ends → ℚ}

theorem generated.zero : generated v (fun _ => 0) := ⟨0, by simp⟩

theorem generated.self (i : ι) : generated v (v i) := by
  classical
  exact ⟨fun j => if i = j then 1 else 0, fun _ => by simp⟩

theorem generated.plus (hg : generated v g) (hh : generated v h) :
    generated v (fun B => g B + h B) := by
  obtain ⟨a,ha⟩ := hg
  obtain ⟨b,hb⟩ := hh
  exact ⟨a+b, fun B => by simp [ha, hb, add_mul, Finset.sum_add_distrib]⟩

theorem generated.scale (c : ℚ) (hg : generated v g) :
    generated v (fun B => c * g B) := by
  obtain ⟨a,ha⟩ := hg
  exact ⟨fun i => c * a i, fun B => by simp [ha, Finset.mul_sum, mul_assoc]⟩

theorem generated.total {κ : Type} (s : Finset κ) (f : κ → Ends → ℚ)
    (hf : ∀ k ∈ s, generated v (f k)) :
    generated v (fun B => ∑ k ∈ s, f k B) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact generated.zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (by simp)).plus (ih fun k hk => hf k (by simp [hk]))

theorem generated.each {κ : Type} [DecidableEq κ] (s : Multiset κ)
    (f : κ → Multiset κ → Ends → ℚ)
    (hf : ∀ k r, s = k ::ₘ r → generated v (f k r)) :
    generated v (fun B => draw s (fun k r => f k r B)) := by
  induction s using Multiset.induction_on generalizing f with
  | empty => simp only [draw_empty]; exact generated.zero
  | cons k s ih =>
    simp only [draw_cons]
    apply (hf k _ rfl).plus
    exact ih (fun x r => f x (k ::ₘ r))
      fun x r hr => hf _ _ (by rw [hr, cons_swap])

theorem generated.polymul {P : Ends → RatPoly} (q : RatPoly) (n : ℕ)
    (hf : ∀ j ≤ n, generated v (fun B => (P B).coeff j)) :
    generated v (fun B => (q * P B).coeff n) := by
  simp only [Polynomial.coeff_mul]
  apply generated.total (Finset.antidiagonal n) (fun i B => q.coeff i.1 * (P B).coeff i.2)
  intro i hi
  exact generated.scale _ (hf i.2 ((Nat.le_add_left _ _).trans (Finset.mem_antidiagonal.mp hi).le))

abbrev Side (s : ℕ) := Fin (s+1) × Fin (s+1)
abbrev Slot (s : ℕ) := Side s × Nat.Partition s

def fill (s : ℕ) (J : Tokens) (h : mass Nat.succ J ≤ s) : Nat.Partition s where
  parts := J.map Nat.succ + replicate (s - mass Nat.succ J) 1
  parts_pos := by
    intro i hi
    rcases mem_add.mp hi with hi | hi
    · obtain ⟨j,_,rfl⟩ := mem_map.mp hi
      exact j.succ_pos
    · rw [eq_of_mem_replicate hi]
      decide
  parts_sum := by
    rw [sum_add, sum_replicate, smul_eq_mul, mul_one]
    exact Nat.add_sub_of_le h

def extract {s : ℕ} (a : Slot s) : Tokens :=
  (a.2.parts - replicate a.1.1.val 1).map Nat.pred

def residual (s : ℕ) (i : Slot s) (B : Ends) : ℚ :=
  (opened 0 (extract i) B).coeff i.1.2

theorem initial_residual (s n : ℕ) (J : Tokens) (h : mass Nat.succ J + n ≤ s) :
    generated (residual s) (fun B => (opened 0 J B).coeff n) := by
  let i : Slot s :=
    ((⟨s-mass Nat.succ J, by omega⟩, ⟨n, by omega⟩), fill s J (by omega))
  have hi : extract i = J := by
    simp [extract, i, fill, Multiset.map_map]
  have he : (fun B => (opened 0 J B).coeff n) = residual s i := by
    funext B
    rw [residual, hi]
  rw [he]
  exact generated.self i

end
end SmalePugh.Proof.Fusion
end

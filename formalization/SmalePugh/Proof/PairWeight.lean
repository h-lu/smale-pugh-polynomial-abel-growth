module

public import SmalePugh.Proof.Pairing
public import SmalePugh.Proof.Meixner
public import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Tactic.Linarith

/-!
# Reversing a bounded polynomial pairing
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Fusion
open SmalePugh.Support.Growth
@[expose] public section


open Multiset Polynomial

variable {α β : Type} [DecidableEq α] [DecidableEq β]

theorem draw_degree {m : Multiset α} {f : α → Multiset α → RatPoly} {n : ℕ}
    (h : ∀ x r, m = x ::ₘ r → (f x r).natDegree ≤ n) :
    (draw m f).natDegree ≤ n := by
  induction m using Multiset.induction_on generalizing f with
  | empty => simp
  | cons x m ih =>
    rw [draw_cons]
    apply natDegree_add_le_of_degree_le (h _ _ rfl)
    apply ih
    intro y r hr
    exact h y (x ::ₘ r) (by rw [hr, cons_swap])

def mass (u : α → ℕ) (m : Multiset α) := (m.map u).sum

omit [DecidableEq α] in
@[simp] theorem mass_cons (u : α → ℕ) (x : α) (m : Multiset α) :
    mass u (x ::ₘ m) = u x + mass u m := by simp [mass]
omit [DecidableEq α] in
@[simp] theorem mass_add (u : α → ℕ) (m n : Multiset α) :
    mass u (m+n) = mass u m + mass u n := by simp [mass]
omit [DecidableEq α] in
@[simp] theorem mass_zero (u : α → ℕ) : mass u 0 = 0 := by simp [mass]

variable {w : α → α → RatPoly} {u : α → ℕ}

theorem wick_degree (hw : ∀ x y, w x y = w y x)
    (hd : ∀ x y, (w x y).natDegree ≤ u x + u y) (m : Multiset α) :
    (wick w m).natDegree ≤ mass u m := by
  induction m using Multiset.case_strongInductionOn with
  | h₀ => simp
  | h₁ x s ih =>
    rw [wick_cons hw]
    apply draw_degree
    intro y r hr
    subst s
    rw [mass_cons, mass_cons, ← add_assoc]
    exact natDegree_mul_le.trans (Nat.add_le_add (hd x y) (ih r (le_of_lt (lt_cons_self _ _))))

theorem wick_rev {v : β → β → RatPoly} (hw : ∀ x y, w x y = w y x)
    (hd : ∀ x y, (w x y).natDegree ≤ u x + u y)
    (hv : ∀ x y, v x y = v y x) (g : α → β)
    (hr : ∀ x y, reflect (u x + u y) (w x y) = v (g x) (g y))
    (m : Multiset α) : reflect (mass u m) (wick w m) = wick v (m.map g) := by
  induction m using Multiset.case_strongInductionOn with
  | h₀ => simp [reflect_one]
  | h₁ x s ih =>
    rw [wick_cons hw, Multiset.map_cons, wick_cons hv, draw_map]
    let h : RatPoly →+ RatPoly := ⟨⟨reflect (mass u (x ::ₘ s)), reflect_zero⟩, fun a b => reflect_add a b _⟩
    change h (draw s (fun y r => w x y * wick w r)) = _
    rw [map_draw]
    apply draw_congr
    intro y r h
    subst s
    dsimp [h]
    rw [mass_cons, mass_cons, ← add_assoc, reflect_mul _ _ (hd x y) (wick_degree hw hd r),
      hr, ih r (le_of_lt (lt_cons_self _ _))]

theorem wick_hom {R S : Type} [CommSemiring R] [CommSemiring S]
    {f : α → α → R} {p : β → β → S}
    (hf : ∀ x y, f x y = f y x) (hp : ∀ x y, p x y = p y x)
    (g : α → β) (h : R →+* S)
    (hg : ∀ x y, h (f x y) = p (g x) (g y))
    (m : Multiset α) : h (wick f m) = wick p (m.map g) := by
  induction m using Multiset.case_strongInductionOn with
  | h₀ => simp
  | h₁ x s ih =>
    rw [wick_cons hf, Multiset.map_cons, wick_cons hp, draw_map, map_draw]
    apply draw_congr
    intro y r he
    subst s
    rw [_root_.map_mul, hg, ih r (le_of_lt (lt_cons_self _ _))]

end
end SmalePugh.Proof.Fusion
end

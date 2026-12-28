module

public import SmalePugh.Support.Formula
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Tactic.Linarith

/-!
# Selecting occurrences in a multiset
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Fusion
open SmalePugh.Support.Growth
@[expose] public section


open Multiset

variable {α β R S : Type} [DecidableEq α] [DecidableEq β]
variable [AddCommMonoid R] [AddCommMonoid S]

def draw (m : Multiset α) (f : α → Multiset α → R) : R :=
  (m.map fun x => f x (m.erase x)).sum

@[simp] theorem draw_empty (f : α → Multiset α → R) : draw 0 f = 0 := by simp [draw]

theorem draw_cons (x : α) (m : Multiset α) (f : α → Multiset α → R) :
    draw (x ::ₘ m) f = f x m + draw m (fun y r => f y (x ::ₘ r)) := by
  rw [draw, map_cons, sum_cons, erase_cons_head, draw]
  congr 1
  apply congrArg Multiset.sum
  apply map_congr rfl
  intro y hy
  by_cases h : x = y
  · subst y
    rw [erase_cons_head, cons_erase hy]
  · rw [erase_cons_tail m h]

theorem draw_congr {m : Multiset α} {f g : α → Multiset α → R}
    (h : ∀ x r, m = x ::ₘ r → f x r = g x r) : draw m f = draw m g := by
  apply congrArg Multiset.sum
  apply map_congr rfl
  exact fun x hx => h x _ (cons_erase hx).symm

theorem draw_add (m n : Multiset α) (f : α → Multiset α → R) :
    draw (m+n) f = draw m (fun x r => f x (r+n)) + draw n (fun x r => f x (m+r)) := by
  induction m using Multiset.induction_on generalizing f with
  | empty => simp
  | cons a m ih =>
    rw [cons_add, draw_cons, ih, draw_cons, add_assoc]
    simp only [cons_add]

theorem draw_map (m : Multiset α) (g : α → β) (f : β → Multiset β → R) :
    draw (m.map g) f = draw m (fun x r => f (g x) (r.map g)) := by
  induction m using Multiset.induction_on generalizing f with
  | empty => simp
  | cons a m ih =>
    rw [map_cons, draw_cons, draw_cons, ih]
    simp only [map_cons]

theorem draw_plus (m : Multiset α) (f g : α → Multiset α → R) :
    draw m (fun x r => f x r + g x r) = draw m f + draw m g :=
  Multiset.sum_map_add

theorem draw_zero (m : Multiset α) : draw m (fun _ _ => (0 : R)) = 0 := sum_map_zero

theorem draw_vanish {m : Multiset α} {f : α → Multiset α → R}
    (h : ∀ x r, m = x ::ₘ r → f x r = 0) : draw m f = 0 :=
  (draw_congr (g := fun _ _ => 0) h).trans (draw_zero _)

theorem draw_swap (m : Multiset α) (f : α → α → Multiset α → R) :
    draw m (fun x r => draw r (fun y s => f x y s)) =
    draw m (fun y r => draw r (fun x s => f x y s)) := by
  induction m using Multiset.induction_on generalizing f with
  | empty => simp
  | cons a m ih =>
    rw [draw_cons, draw_cons a m (f := fun y r => draw r (fun x s => f x y s))]
    simp only [draw_cons, draw_plus]
    rw [ih (fun x y s => f x y (a ::ₘ s)), add_left_comm]

theorem map_draw (m : Multiset α) (f : α → Multiset α → R) {F : Type}
    [FunLike F R S] [AddMonoidHomClass F R S] (g : F) :
    g (draw m f) = draw m (fun x r => g (f x r)) := by
  induction m using Multiset.induction_on generalizing f with
  | empty => simp
  | cons a m ih => rw [draw_cons, draw_cons, _root_.map_add, ih]

theorem sum_draw {ι : Type} (s : Finset ι) (m : Multiset α) (f : ι → α → Multiset α → R) :
    (∑ i ∈ s, draw m (f i)) = draw m (fun x r => ∑ i ∈ s, f i x r) := by
  induction m using Multiset.induction_on generalizing f with
  | empty => simp
  | cons a m ih =>
    simp only [draw_cons, Finset.sum_add_distrib]
    rw [ih (fun i x r => f i x (a ::ₘ r))]

theorem mul_draw {K : Type} [CommSemiring K] (m : Multiset α) (a : K)
    (f : α → Multiset α → K) : a * draw m f = draw m (fun x r => a * f x r) :=
  Multiset.sum_map_mul_left.symm

end
end SmalePugh.Proof.Fusion
end

module

public import SmalePugh.Proof.CompactDerivatives
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Strict signs for the two leading minors under the certified error budget
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.PF
open SmalePugh.Support
@[expose] public section

open Bern


structure Close (a b m e : ℝ) : Prop where
  one : |a| ≤ m
  two : |b| ≤ m
  dist : |a-b| ≤ e

namespace Close
variable {a b m e c d n u : ℝ}

theorem mul (h : Close a b m e) (k : Close c d n u) :
    Close (a*c) (b*d) (m*n) (e*n+m*u) := by
  have hm := (abs_nonneg _).trans h.two
  have he := (abs_nonneg _).trans h.dist
  constructor
  · rw [abs_mul]; exact mul_le_mul h.one k.one (abs_nonneg _) hm
  · rw [abs_mul]; exact mul_le_mul h.two k.two (abs_nonneg _) hm
  rw [show a*c-b*d = (a-b)*c+b*(c-d) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul h.dist k.one (abs_nonneg _) he)
    (mul_le_mul h.two k.dist (abs_nonneg _) hm)

theorem add (h : Close a b m e) (k : Close c d n u) :
    Close (a+c) (b+d) (m+n) (e+u) := by
  refine ⟨(abs_add_le _ _).trans (add_le_add h.one k.one),
    (abs_add_le _ _).trans (add_le_add h.two k.two),?_⟩
  rw [show a+c-(b+d) = a-b+(c-d) by ring]
  exact (abs_add_le _ _).trans (add_le_add h.dist k.dist)

theorem sub (h : Close a b m e) (k : Close c d n u) :
    Close (a-c) (b-d) (m+n) (e+u) := by
  refine ⟨(abs_sub _ _).trans (add_le_add h.one k.one),
    (abs_sub _ _).trans (add_le_add h.two k.two),?_⟩
  rw [show a-c-(b-d) = a-b-(c-d) by ring]
  exact (abs_sub _ _).trans (add_le_add h.dist k.dist)

end Close

theorem close_of_error {x a b : ℝ} (hx : x ∈ Ioo (0:ℝ) 1)
    (hb : |b| ≤ 4) (he : |a-b| ≤ x^2/100000) : Close a b 5 (x^2/100000) := by
  have h := pow_le_one₀ hx.1.le hx.2.le (n := 2)
  exact ⟨by linarith [abs_sub_abs_le_abs_sub a b],by linarith,he⟩

theorem minor_signs {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) {v w z : Vec}
    (hv : ∀ i, |v i-f x i| ≤ x^2/100000)
    (hw : ∀ i, |w i-f₁ x i| ≤ x^2/100000)
    (hz : ∀ i, |z i-f₂ x i| ≤ x^2/100000) :
    1/20 ≤ cross v w ∧ x^2/10 ≤ det v w z := by
  have hx' := Ioo_subset_Ico_self hx
  have h (i : Idx) := close_of_error hx (shape_bounds hx' i).1 (hv i)
  have k (i : Idx) := close_of_error hx (shape_bounds hx' i).2.1 (hw i)
  have l (i : Idx) := close_of_error hx (shape_bounds hx' i).2.2 (hz i)
  have c (i j : Idx) := ((h i).mul (k j)).sub ((k i).mul (h j))
  constructor
  · have hh := cross_bound hx'
    unfold cross at *
    linarith only [hh,(abs_le.mp (c 0 1).dist).1,pow_le_one₀ hx.1.le hx.2.le (n := 2)]
  have hd := (((c 0 1).mul (l 2)).add ((c 1 2).mul (l 0))).add ((c 2 0).mul (l 1))
  have hh := det_bound hx'
  unfold det cross at hh ⊢
  linarith only [hh,(abs_le.mp hd.dist).1,sq_nonneg x]


end
end SmalePugh.Proof.PF
end

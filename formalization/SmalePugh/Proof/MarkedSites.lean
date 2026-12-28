module

public import SmalePugh.Proof.SignLayout
import Mathlib.Tactic.Linarith

/-!
# Placing two sites on opposite sides of each concentration center
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Nodes
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Generic Polynomial

variable {g : Polynomial ℝ} {a : Layout}

theorem two_points (ha : a.Fits g) (j : Bool) :
    ∃ (c : ℝ) (x : Bool → ℝ), c ∈ a.zone j ∧ (∀ i, x i ∈ a.zone j) ∧
      x true ≠ x false ∧ (∀ i, 0 < sgn i * g.eval c * (x i - c)) := by
  obtain ⟨ho,_,⟨c,hc⟩,_,hs⟩ := ha.2.2 j
  obtain ⟨l,u,hh,hu⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds hc)
  obtain ⟨x,hx,hx'⟩ := exists_between hh.1
  obtain ⟨y,hy,hy'⟩ := exists_between hh.2
  have hx₀ := hu (show x ∈ Ioo l u from ⟨hx,hx'.trans hh.2⟩)
  have hy₀ := hu (show y ∈ Ioo l u from ⟨hh.1.trans hy,hy'⟩)
  rcases (right_ne_zero_of_mul (hs _ hc).ne').lt_or_gt with h|h
  · refine ⟨c,fun i => if i then x else y,hc,?_,(hx'.trans hy).ne,?_⟩
    · intro i; cases i; exact hy₀; exact hx₀
    intro i
    cases i <;> simp only [sgn,Bool.false_eq_true,ite_true,ite_false,one_mul,neg_one_mul]
    · exact mul_pos (neg_pos.mpr h) (sub_pos.mpr hy)
    exact mul_pos_of_neg_of_neg h (sub_neg.mpr hx')
  refine ⟨c,fun i => if i then y else x,hc,?_,(hx'.trans hy).ne',?_⟩
  · intro i; cases i; exact hx₀; exact hy₀
  intro i
  cases i <;> simp only [sgn,Bool.false_eq_true,ite_true,ite_false,one_mul,neg_one_mul]
  · exact mul_pos_of_neg_of_neg (neg_neg_of_pos h) (sub_neg.mpr hx')
  exact mul_pos h (sub_pos.mpr hy)

theorem different {x y : ℝ} (ha : a.Fits g) (hx : x ∈ a.zone true)
    (hy : y ∈ a.zone false) : g.eval x * g.eval y < 0 := by
  have h₁ := (ha.2.2 true).2.2.2.2 x hx
  have h₂ := (ha.2.2 false).2.2.2.2 y hy
  rcases sign_cases ha.2.1 with he|he
  · simp [sideSign,he] at h₁ h₂; exact mul_neg_of_pos_of_neg h₁ h₂
  simp [sideSign,he] at h₁ h₂; exact mul_neg_of_neg_of_pos h₁ h₂

structure Marks (g : Polynomial ℝ) (s : Sites) (y : Bool → ℝ) : Prop where
  between : ∀ j, y j ∈ uIoo (edge j) s.cut
  flip : g.eval (y true) * g.eval (y false) < 0
  order : ∀ i j, 0 < sgn i * g.eval (y j) * (s.x (i,j) - y j)
  sites : ∀ i, g.eval (s.x (i,true)) * g.eval (s.x (i,false)) < 0

theorem marked_sites (hg : ChangesSign g) : ∃ s y, Marks g s y := by
  obtain ⟨a,ha⟩ := (layout_exists g).mp hg
  choose y x hy hx he ho using two_points ha
  have hi : Function.Injective (fun j : Tag => x j.2 j.1) := by
    rintro ⟨i,j⟩ ⟨k,m⟩ h
    change x j i = x m k at h
    have h' : j = m := by
      have hl (i k : Bool) : x true i ≠ x false k := by
        intro ht
        have hv := different ha (hx true i) (hx false k)
        rw [ht] at hv
        exact hv.not_ge (mul_self_nonneg _)
      cases j <;> cases m
      · rfl
      · exact (hl k i h.symm).elim
      · exact (hl i k h).elim
      · rfl
    subst m
    cases i <;> cases k <;> first | rfl | exact (he j h).elim | exact (he j h.symm).elim
  exact ⟨⟨a.cut,ha.1,_,hi,fun j => (ha.2.2 _).2.2.2.1 (hx j.2 j.1)⟩,y,
    fun j => (ha.2.2 j).2.2.2.1 (hy j),different ha (hy true) (hy false),
      fun i j => ho j i, fun i => different ha (hx true i) (hx false i)⟩

end
end SmalePugh.Proof.Nodes
end

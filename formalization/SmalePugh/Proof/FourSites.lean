module

public import SmalePugh.Proof.SingleLaw
import Mathlib.Tactic.Linarith

/-!
# The four passage sites and a common direction for the two shots
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Nodes
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Generic

abbrev Tag := Bool × Bool

def sgn (i : Bool) : ℝ := if i then 1 else -1

theorem sgn_mem (i : Bool) : sgn i ∈ signs := by cases i <;> simp [sgn,signs]

theorem for_signs {P : ℝ → Prop} (h : ∀ i, P (sgn i)) : ∀ σ ∈ signs, P σ := by
  intro σ hσ
  rcases sign_cases hσ with rfl|rfl
  · exact h true
  exact h false

structure Sites where
  cut : ℝ
  hc : cut ∈ Ioo (0:ℝ) 1
  x : Tag → ℝ
  inj : Function.Injective x
  place : ∀ i, x i ∈ uIoo (edge i.2) cut

variable (s : Sites)

theorem Sites.left (i : Bool) : s.x (i,true) ∈ Ioo 0 s.cut := by
  simpa only [edge,ite_true,uIoo_of_gt s.hc.1,uIoo_of_lt s.hc.1] using s.place (i,true)

theorem Sites.right (i : Bool) : s.x (i,false) ∈ Ioo s.cut 1 := by
  simpa only [edge,Bool.false_eq_true,ite_false,uIoo_of_gt s.hc.2] using s.place (i,false)

theorem Sites.inside (i : Tag) : s.x i ∈ Ioo (0:ℝ) 1 := by
  rcases i with ⟨i,_|_⟩
  · exact ⟨s.hc.1.trans (s.right i).1,(s.right i).2⟩
  exact ⟨(s.left i).1,(s.left i).2.trans s.hc.2⟩

def Sites.join (D : Tag → ℝ) (i : Bool) : Cut :=
  ⟨s.cut,decide (0 < D (i,true)),Ioo_subset_Icc_self s.hc⟩

theorem Sites.half (D : Tag → ℝ) (i j : Bool) :
    uIcc ((s.join D i).a j) ((s.join D i).b j) = uIcc (edge j) s.cut := by
  unfold Cut.a Cut.b
  split
  · rfl
  exact uIcc_comm _ _

theorem Sites.other_side {i : Tag} {j : Bool} (h : s.x i ∈ uIcc (edge j) s.cut) :
    i.2 = j := by
  rcases i with ⟨i,_|_⟩ <;> cases j
  · rfl
  · rw [show edge true = 0 from rfl,uIcc_of_lt s.hc.1] at h
    exact ((s.right i).1.not_ge h.2).elim
  · rw [show edge false = 1 from rfl,uIcc_of_gt s.hc.2] at h
    exact ((s.left i).2.not_ge h.1).elim
  · rfl

theorem Sites.no_site {i j : Bool} {t : ℝ} (ht : t ∈ uIcc (edge j) s.cut)
    (h : t ≠ s.x (i,j)) (h' : t ≠ s.x (!i,j)) : ∀ u, t ≠ s.x u := by
  rintro ⟨u,v⟩ rfl
  have hv : v = j := s.other_side ht
  subst v
  cases i <;> cases u <;> first | exact h rfl | exact h' rfl

def Across (D : Tag → ℝ) := ∀ i, D (i,true) * D (i,false) < 0

theorem Sites.direction {D : Tag → ℝ} (hd : Across D) (i j : Bool) :
    D (i,j)*((s.join D i).a j-s.x (i,j)) < 0 ∧
      0 < D (i,j)*((s.join D i).b j-s.x (i,j)) := by
  have h₁ := s.left i
  have h₂ := s.right i
  rcases mul_neg_iff.mp (hd i) with ⟨hp,hn⟩|⟨hn,hp⟩
  · cases j <;> simp only [Cut.a,Cut.b,Sites.join,decide_eq_true_eq,hp,
      edge,ite_true,ite_false,Bool.false_eq_true]
    · exact ⟨mul_neg_of_neg_of_pos hn (sub_pos.mpr h₂.2),
        mul_pos_of_neg_of_neg hn (sub_neg.mpr h₂.1)⟩
    exact ⟨mul_neg_of_pos_of_neg hp (sub_neg.mpr h₁.1),mul_pos hp (sub_pos.mpr h₁.2)⟩
  · cases j <;> simp only [Cut.a,Cut.b,Sites.join,decide_eq_true_eq,hn.not_gt,
      edge,ite_true,ite_false,Bool.false_eq_true]
    · exact ⟨mul_neg_of_pos_of_neg hp (sub_neg.mpr h₂.1),mul_pos hp (sub_pos.mpr h₂.2)⟩
    exact ⟨mul_neg_of_neg_of_pos hn (sub_pos.mpr h₁.2),
      mul_pos_of_neg_of_neg hn (sub_neg.mpr h₁.1)⟩

end
end SmalePugh.Proof.Nodes
end

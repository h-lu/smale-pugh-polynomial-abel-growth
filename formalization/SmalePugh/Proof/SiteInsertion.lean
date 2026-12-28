module

public import SmalePugh.Proof.PrimitivePoly
import Mathlib.Tactic.Linarith

/-!
# Exact insertion of four local polynomials up to a common contact order
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Nodes
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Polynomial Kinetics Finset Gaps

def basis (s : Sites) (m : ℕ) (i : Tag) := high (anchor s i) (2*m)

def insertAt (s : Sites) (m : ℕ) (D : Polynomial ℝ) (V : Tag → Polynomial ℝ) :=
  baseShape s m * D + ∑ i, basis s m i * V i

variable {s : Sites} {m : ℕ}

theorem basis_ends (s : Sites) (hm : 0 < m) (i : Tag) :
    (basis s m i).eval 0 = 0 ∧ (basis s m i).eval 1 = 0 := by
  obtain ⟨W,hW⟩ := high_dvd (anchor s i) (2*m)
  simp [basis,hW,(anchor_ends s i).1,(anchor_ends s i).2,zero_pow (by omega : 2*m ≠ 0)]

theorem basis_contact (s : Sites) (m : ℕ) (i j : Tag) :
    ∃ W : Polynomial ℝ, basis s m j = (if j = i then 1 else 0) + (X-C (s.x i))^(2*m)*W := by
  by_cases he : j = i
  · subst j
    have hd : X-C (s.x i) ∣ 1-anchor s i := dvd_iff_isRoot.mpr (by simp [IsRoot])
    obtain ⟨W,hW⟩ := (pow_dvd_pow_of_dvd hd (2*m)).trans (low_dvd (anchor s i) (2*m))
    refine ⟨-W,?_⟩
    rw [basis,ite_eq_left rfl,mul_neg,← hW]
    exact eq_add_neg_of_add_eq (split_cut _ _)
  have hd : X-C (s.x i) ∣ anchor s j := dvd_iff_isRoot.mpr (anchor_other s he)
  obtain ⟨W,hW⟩ := (pow_dvd_pow_of_dvd hd (2*m)).trans (high_dvd (anchor s j) (2*m))
  exact ⟨W,by rwa [basis,ite_eq_right he,zero_add]⟩

theorem insertion_formula (s : Sites) (m : ℕ) (i : Tag) :
    ∃ (T : Polynomial ℝ) (W : Tag → Polynomial ℝ), 0 < T.eval (s.x i) ∧
      ∀ D V, insertAt s m D V = V i + (X-C (s.x i))^(2*m) *
        (T*D + ∑ j, W j * V j) := by
  obtain ⟨U,hU,hu⟩ := s.vanish_split i
  choose W hW using basis_contact s m i
  refine ⟨U^(2*m),W,?_,fun D V => ?_⟩
  · rw [eval_pow,pow_mul]
    exact pow_pos (sq_pos_of_ne_zero hu) _
  simp only [insertAt,baseShape,hU,mul_pow,hW,add_mul,sum_add_distrib,
    mul_assoc,← mul_sum,ite_mul,one_mul,zero_mul,sum_ite_eq',Finset.mem_univ,ite_true]
  ring

theorem insertion_at (s : Sites) (hm : 0 < m) (i : Tag) (D V) :
    (insertAt s m D V).eval (s.x i) = (V i).eval (s.x i) := by
  obtain ⟨_,_,_,hh⟩ := insertion_formula s m i
  simp only [hh,eval_add,eval_mul,eval_pow,eval_sub,eval_X,eval_C,sub_self,
    zero_pow (by omega : 2*m ≠ 0),zero_mul,add_zero]

theorem insertion_ends {D : Polynomial ℝ} (hm : 0 < m)
    (h : (baseShape s m*D).eval 0 = (baseShape s m*D).eval 1) (V) :
    (insertAt s m D V).eval 0 = (insertAt s m D V).eval 1 := by
  rw [insertAt,eval_add,eval_add,h]
  simp only [eval_finsetSum,eval_mul,fun i => (basis_ends s hm i).1,
    fun i => (basis_ends s hm i).2,zero_mul,sum_const_zero]

theorem insertion_degree (s : Sites) (m : ℕ) {D : Polynomial ℝ} {V : Tag → Polynomial ℝ}
    {k : ℕ} (hd : D.natDegree ≤ k) (hv : ∀ i, (V i).natDegree ≤ k) :
    (insertAt s m D V).natDegree ≤ 24*m+k := by
  refine (natDegree_add_le _ _).trans (max_le (natDegree_mul_le_of_le ?_ hd)
    (natDegree_sum_le_of_forall_le _ _ fun i _ => natDegree_mul_le_of_le ?_ (hv i)))
  · simp only [baseShape,natDegree_pow,Sites.vanish,rootsOn_degree,card_univ,Tag,
      Fintype.card_prod,Fintype.card_bool]
    omega
  unfold basis
  exact (high_degree _ _).trans ((Nat.mul_le_mul_left _ (anchor_degree _ _)).trans (by omega))

end
end SmalePugh.Proof.Nodes
end

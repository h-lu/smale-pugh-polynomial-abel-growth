module

public import SmalePugh.Proof.CardinalPolynomials
import Mathlib.Tactic.Linarith

/-!
# Packing an ordered array of motions into a positive polynomial of fixed degree
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Kinetics
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Polynomial Finset

def point {L : ℕ} (i : Fin L) := (i.val : ℝ)

def GoodList {L : ℕ} (m : ℕ) (w : Fin L → Letter) : Prop :=
  ∀ i, 0 < (w i).1 ∧ Profile (w i).2 ∧ (w i).2.natDegree ≤ m

variable {L m J : ℕ} {w : Fin L → Letter} {u : ℝ}

theorem point_injective (L : ℕ) : Function.Injective (@point L) := fun _ _ he =>
  Fin.ext (Nat.cast_injective he)

def localPart (m : ℕ) (w : Fin L → Letter) (u : ℝ) (i : Fin L) :=
  cardPoly point i ^ (2*m) *
    (w i).2.comp (C ((u*(w i).1)⁻¹) * (X-C (point i)))

def supplement (m J L : ℕ) : Polynomial ℝ :=
  (rootsOn (@point L) univ)^(2*m) * X^(2*m*(J-L))

def basePoly (m J : ℕ) (w : Fin L → Letter) (u : ℝ) :=
  supplement m J L + (C u + ∑ i, localPart m w u i)

def packed (m J : ℕ) (w : Fin L → Letter) (u : ℝ) :=
  (basePoly m J w u).comp (C u * X)

theorem localPart_eval (m : ℕ) (w : Fin L → Letter) (u : ℝ) (i : Fin L) (v : ℝ) :
    (localPart m w u i).eval v = (cardPoly point i).eval v ^ (2*m) *
      (w i).2.eval ((v-point i)/(u*(w i).1)) := by
  simp only [localPart,eval_mul,eval_pow,eval_comp,eval_C,eval_sub,eval_X,div_eq_inv_mul]

theorem packed_eval (m J : ℕ) (w : Fin L → Letter) (u v : ℝ) :
    (packed m J w u).eval v =
    (supplement m J L).eval (u*v) + (u + ∑ i, (localPart m w u i).eval (u*v)) := by
  simp only [packed,basePoly,eval_comp,eval_mul,eval_C,eval_X,eval_add,eval_finsetSum]

theorem supplement_degree (m : ℕ) (hJ : L ≤ J) : (supplement m J L).natDegree = 2*m*J := by
  rw [supplement,natDegree_mul (pow_ne_zero _ (rootsOn_ne _ _)) (pow_ne_zero _ X_ne_zero),
    natDegree_pow,natDegree_X_pow,rootsOn_degree,card_univ,Fintype.card_fin,
    ← Nat.mul_add,Nat.add_sub_of_le hJ]

theorem degree_local (hm : 0 < m) (hw : GoodList m w) (i : Fin L) :
    (localPart m w u i).natDegree < 2*m*L := by
  unfold localPart
  apply natDegree_mul_le.trans_lt
  rw [natDegree_pow,natDegree_comp]
  have h₁ := cardPoly_degree point i
  rw [Fintype.card_fin] at h₁
  have h₂ : (C ((u*(w i).1)⁻¹) * (X-C (point i))).natDegree ≤ 1 :=
    (natDegree_C_mul_le _ _).trans (natDegree_X_sub_C _).le
  refine (Nat.add_le_add (Nat.mul_le_mul_left _ h₁) (Nat.mul_le_mul (hw i).2.2 h₂)).trans_lt ?_
  have he : L-1+1=L := Nat.sub_add_cancel (by have := i.isLt; omega)
  have ht := congrArg (2*m*·) he
  rw [mul_add] at ht
  omega

theorem degree_packed (hm : 0 < m) (hJ : L ≤ J) (hj : 0 < J) (hw : GoodList m w)
    (hu : 0 < u) : (packed m J w u).natDegree = 2*m*J := by
  have hk : 0 < 2*m*J := by positivity
  have hs : (∑ i, localPart m w u i).natDegree < 2*m*J := by
    have he : (∑ i, localPart m w u i).natDegree ≤ 2*m*J-1 := by
      apply natDegree_sum_le_of_forall_le
      intro i _
      exact Nat.le_sub_one_of_lt ((degree_local hm hw i).trans_le (Nat.mul_le_mul_left _ hJ))
    omega
  have ha : (C u + ∑ i, localPart m w u i).natDegree < (supplement m J L).natDegree := by
    rw [supplement_degree m hJ]
    exact (natDegree_add_le _ _).trans_lt (max_lt (by simpa using hk) hs)
  rw [packed,natDegree_comp,basePoly,natDegree_add_eq_left_of_natDegree_lt ha,
    supplement_degree m hJ,natDegree_mul (C_ne_zero.mpr hu.ne') X_ne_zero,natDegree_C,
    natDegree_X,zero_add,mul_one]

theorem part_nonneg (hw : GoodList m w) (i : Fin L) (u v : ℝ) :
    0 ≤ (localPart m w u i).eval v := by
  rw [localPart_eval]
  exact mul_nonneg ((even_two.mul_right m).pow_nonneg _) ((hw i).2.1.2.2 _)

theorem supplement_nonneg (m J L : ℕ) (v : ℝ) : 0 ≤ (supplement m J L).eval v := by
  simp only [supplement,eval_mul,eval_pow,eval_X]
  exact mul_nonneg ((even_two.mul_right m).pow_nonneg _)
    (((even_two.mul_right m).mul_right _).pow_nonneg _)

theorem packed_pos (J : ℕ) (hw : GoodList m w) (hu : 0 < u) (v : ℝ) :
    0 < (packed m J w u).eval v := by
  rw [packed_eval]
  exact add_pos_of_nonneg_of_pos (supplement_nonneg _ _ _ _)
    (add_pos_of_pos_of_nonneg hu (sum_nonneg fun i _ => part_nonneg hw _ _ _))

theorem packed_profile (hm : 0 < m) (hJ : L ≤ J) (hj : 0 < J) (hw : GoodList m w)
    (hu : 0 < u) : Profile (packed m J w u) := by
  unfold Profile
  rw [degree_packed hm hJ hj hw hu]
  exact ⟨by positivity,(even_two.mul_right _).mul_right _,fun v => (packed_pos J hw hu v).le⟩

end
end SmalePugh.Proof.Kinetics
end

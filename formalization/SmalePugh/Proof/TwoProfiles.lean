module

public import SmalePugh.Proof.ComplementaryWeights
import Mathlib.Tactic.Linarith

/-!
# Two positive profiles localized on a branch of the reciprocal equation
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Nodes
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Polynomial Kinetics Finset

def zoomPoly (Q : Polynomial ℝ) (c δ : ℝ) :=
  Q.comp (C δ⁻¹ * (X-C c))

theorem eval_zoomPoly (Q : Polynomial ℝ) (c δ t : ℝ) :
    (zoomPoly Q c δ).eval t = Q.eval (zoom c δ t) := by
  simp [zoomPoly,eval_comp,zoom,div_eq_inv_mul]

theorem zoom_degree (Q : Polynomial ℝ) (c δ : ℝ) :
    (zoomPoly Q c δ).natDegree ≤ Q.natDegree := by
  rw [zoomPoly,natDegree_comp]
  exact (Nat.mul_le_mul_left _ ((natDegree_C_mul_le _ _).trans
    (natDegree_X_sub_C _).le)).trans_eq (Nat.mul_one _)

theorem tilt_le (Q : Polynomial ℝ) (d : ℝ) : (tilt Q d).natDegree ≤ Q.natDegree := by
  rw [tilt,natDegree_comp]
  exact (Nat.mul_le_mul_left _ ((natDegree_C_mul_le _ _).trans
    (natDegree_X (R := ℝ)).le)).trans_eq (Nat.mul_one _)

variable {first : Bool} {n q : ℕ} (p : Data first n q) (s : Sites) (D : Tag → ℝ)

def localQ (u : Tag) : Polynomial ℝ := tilt (p.Q u.2) (D u)

theorem localQ_degree (u : Tag) : (localQ p D u).natDegree ≤ q :=
  (tilt_le _ _).trans_eq (p.shape _).1

theorem localQ_pos (u : Tag) (t : ℝ) : 0 < (localQ p D u).eval t :=
  by rw [localQ,eval_tilt]; exact (p.shape _).2 _

def piece (i : Bool) (δ : ℝ) (j : Bool) :=
  anchor s (i,j) ^ (2*(q+2)) * zoomPoly (localQ p D (i,j)) (s.x (i,j)) δ

def pairLocal (i : Bool) (δ : ℝ) := ∑ j, piece p s D i δ j

theorem pairLocal_degree (i : Bool) (δ : ℝ) : (pairLocal p s D i δ).natDegree ≤ 13*(q+2) := by
  apply natDegree_sum_le_of_forall_le
  intro j _
  unfold piece
  rw [show 13*(q+2) = 2*(q+2)*6+(q+2) by ring]
  exact natDegree_mul_le_of_le
    (natDegree_pow_le.trans (Nat.mul_le_mul_left _ (anchor_degree _ _)))
    ((zoom_degree _ _ _).trans ((localQ_degree p _ _).trans (by omega)))

theorem piece_eval (i j : Bool) (δ t : ℝ) :
    (piece p s D i δ j).eval t = (anchor s (i,j)).eval t ^ (2*(q+2)) *
      (localQ p D (i,j)).eval (zoom (s.x (i,j)) δ t) := by
  rw [piece,eval_mul,eval_pow,eval_zoomPoly]

theorem pairLocal_ends (i : Bool) (δ : ℝ) :
    (pairLocal p s D i δ).eval 0 = (pairLocal p s D i δ).eval 1 := by
  simp [pairLocal,piece_eval,fun u => (anchor_ends s u).1,
    fun u => (anchor_ends s u).2]

theorem piece_nonneg (i j : Bool) (δ t : ℝ) : 0 ≤ (piece p s D i δ j).eval t := by
  rw [piece_eval]
  exact mul_nonneg ((even_two.mul_right _).pow_nonneg _) (localQ_pos p _ _ _).le

theorem pairLocal_nonneg (i : Bool) (δ t : ℝ) : 0 ≤ (pairLocal p s D i δ).eval t := by
  rw [pairLocal,eval_finsetSum]
  exact sum_nonneg fun j _ => piece_nonneg _ _ _ _ _ _ _

theorem piece_le (i j : Bool) (δ t : ℝ) :
    (piece p s D i δ j).eval t ≤ (pairLocal p s D i δ).eval t := by
  rw [pairLocal,eval_finsetSum]
  exact single_le_sum (fun k _ => piece_nonneg p s D i k δ t) (mem_univ j)

theorem pairLocal_small (i : Bool) (t : ℝ) :
    Tendsto (fun z : ℝ × ℝ => z.1^(q+2) * (pairLocal p s D i z.1).eval z.2)
      (approach t) (𝓝 0) := by
  simp only [pairLocal,eval_finsetSum,mul_sum,piece_eval]
  rw [show (0:ℝ) = ∑ _j : Bool, (0:ℝ) by simp]
  apply tendsto_finsetSum
  intro j _
  have hh := damped_eval (q := q+2) (small_param t) ((local_time t).sub_const (s.x (i,j)))
    ((localQ_degree p D (i,j)).trans_lt (by omega))
  have ha := ((((anchor s (i,j)).continuous.tendsto t).comp
    (local_time t)).pow (2*(q+2))).mul hh
  rw [mul_zero] at ha
  exact ha.congr fun z => mul_left_comm _ _ _

theorem pairLocal_limit (i j : Bool) :
    LocalLimit (𝓝[>] 0) (closeUp id (s.x (i,j)) (fun δ => (pairLocal p s D i δ).eval))
      (localQ p D (i,j)).eval := by
  intro v
  have hh (k : Bool) : Tendsto (fun z : ℝ × ℝ =>
      (piece p s D i z.1 k).eval (readAt (s.x (i,j)) z.1 z.2)) (approach v)
      (𝓝 (if j = k then (localQ p D (i,j)).eval v else 0)) := by
    by_cases he : j = k
    · subst k
      rw [ite_eq_left rfl]
      have hm := read_limit (δ := id) (l := 𝓝[>] 0) tendsto_id (s.x (i,j)) v
      have ht := ((((anchor s (i,j)).continuous.tendsto _).comp hm).pow (2*(q+2))).mul
        (((localQ p D (i,j)).continuous.tendsto _).comp (local_time v))
      rw [anchor_self,one_pow,one_mul] at ht
      apply ht.congr'
      filter_upwards [pos_param v] with z hz
      rw [piece_eval,zoom_read _ _ hz.ne']
      rfl
    rw [ite_eq_right he]
    have hd : (X-C (s.x (i,j))) ∣ anchor s (i,k) :=
      dvd_iff_isRoot.mpr (anchor_other s (by simp [Ne.symm he]))
    have hf := foreign_limit (y := s.x (i,k)) (a := 1) (b := 1) hd
      ((localQ_degree p D (i,k)).trans_lt (by omega : q < 2*(q+2))) v
    simpa only [piece_eval,place,one_mul,mul_one,zoom,readAt] using hf
  have he := tendsto_finsetSum univ (fun j _ => hh j)
  simpa only [closeUp,id_eq,pairLocal,eval_finsetSum,sum_ite_eq,Finset.mem_univ,ite_true]
    using he


end
end SmalePugh.Proof.Nodes
end

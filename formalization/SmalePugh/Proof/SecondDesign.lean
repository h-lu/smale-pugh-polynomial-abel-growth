module

public import SmalePugh.Proof.NegativeJet
import Mathlib.Tactic.Linarith

/-!
# Polynomial family with a prescribed quadratic coefficient
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Second
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Kinetics Generic Gaps Nodes Polynomial Real

def direction (g : Polynomial ℝ) (s : Sites) (i : Tag) :=
  -2 * sgn i.1 * g.eval (s.x i)

theorem directions {g : Polynomial ℝ} {s : Sites} {y : Bool → ℝ} (h : Marks g s y) :
    Across (direction g s) := by
  intro i
  have hn := h.sites i
  have hp : 0 < (-2 * sgn i)^2 := by cases i <;> norm_num [sgn]
  convert mul_neg_of_pos_of_neg hp hn using 1
  simp only [direction]
  ring

structure Design (g : Polynomial ℝ) (n q m : ℕ) where
  s : Sites
  p : Data false n q
  b : Background g s m
  high : 4*q+2 < 2*m
  across : Across (direction g s)

namespace Design
variable {g : Polynomial ℝ} {n q m : ℕ} (d : Design g n q m)

def Q (i : Tag) := localQ d.p (direction g d.s) i

def D (p : Knobs) := d.b.D + C (p none)*d.b.E

def V (δ : ℝ) (p : Knobs) (i : Tag) :=
  if i.1 then upJet (d.Q i) q (d.s.x i) δ
  else downJet g (d.Q i) q (d.s.x i) (d.b.R p i.2) δ

def P (δ : ℝ) (p : Knobs) := insertAt d.s m (d.D p) (d.V δ p)

include d in
theorem long : 4 ≤ q := d.p.length

include d in
theorem qpos : 0 < q := by have := d.p.length; omega

include d in
theorem mpos : 0 < m := by have := d.high; omega

theorem Qpos (i : Tag) (v : ℝ) : 0 < (d.Q i).eval v := localQ_pos d.p _ _ _

theorem Qdeg (i : Tag) : (d.Q i).natDegree = q := localQ_exact d.p d.across _

theorem Qlead (i : Tag) : 0 < (d.Q i).leadingCoeff := localQ_lead d.p d.across _

theorem P_ends (δ : ℝ) (p : Knobs) : (d.P δ p).eval 0 = (d.P δ p).eval 1 :=
  insertion_ends d.mpos (d.b.ends_H p) _

theorem P_mark (δ : ℝ) (p : Knobs) (i : Tag) :
    (d.P δ p).eval (d.s.x i) = (d.V δ p i).eval (d.s.x i) :=
  insertion_at d.s d.mpos _ _ _

theorem positive_mark (δ : ℝ) (p : Knobs) (j : Bool) :
    (d.P δ p).eval (d.s.x (true,j)) = δ^(2*q+1)*(d.Q (true,j)).eval 0 := by
  simp only [d.P_mark,V,ite_true,up_eval,zoom,sub_self,zero_div]

theorem negative_mark (δ : ℝ) (p : Knobs) (j : Bool) :
    (d.P δ p).eval (d.s.x (false,j)) = δ^q*d.b.R p j := by
  simp only [d.P_mark,V,Bool.false_eq_true,ite_false,down_mark]

theorem degree {k : ℕ} (hd : d.b.D.natDegree ≤ k) (he : d.b.E.natDegree ≤ k)
    (δ : ℝ) (p : Knobs) :
    (d.P δ p).natDegree ≤ 24*m + (k + 2*q + g.natDegree + 1) := by
  have hl := d.p.length
  apply insertion_degree
  · exact ((natDegree_add_le _ _).trans (max_le hd ((natDegree_C_mul_le _ _).trans he))).trans
      (by omega)
  intro i
  unfold V
  split
  · exact (up_degree (d.Qdeg i).le _ _).trans (by omega)
  exact (down_degree g (d.Qdeg i).le (by omega) _ _ _).trans (by omega)

theorem D_cont : Continuous (fun z : Knobs × ℝ => (d.D z.1).eval z.2) := by
  simp only [D,eval_add,eval_mul,eval_C]
  fun_prop

end Design

end
end SmalePugh.Proof.Second
end

module

public import SmalePugh.Proof.MarkedPeaks
import Mathlib.Tactic.Linarith

/-!
# A zero weighted mean with opposite values at the two families of sites
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Nodes
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Gaps Polynomial Kinetics

def slopeAt (a : ℝ) (j : Bool) := if j then a else -a

variable {a : ℝ} {s : Sites} {g : Polynomial ℝ} {y : Bool → ℝ}

theorem Marks.slope (h : Marks g s y) (j : Bool) :
    0 < slopeAt (g.eval (y true)) j * g.eval (y j) := by
  cases j
  · simpa only [slopeAt,Bool.false_eq_true,ite_false,neg_mul,neg_pos] using h.flip
  exact mul_self_pos.mpr (left_ne_zero_of_mul h.flip.ne)

theorem Marks.local_sign (h : Marks g s y) (i j : Bool) :
    0 < sgn i * (-slopeAt (g.eval (y true)) j +
      2 * (if y j < s.x (i,j) then slopeAt (g.eval (y true)) j else 0)) := by
  let b := sgn i * slopeAt (g.eval (y true)) j
  have hh : 0 < b * (s.x (i,j)-y j) := by
    have hp := mul_pos (h.order i j) (h.slope j)
    have he : 0 < b * (s.x (i,j)-y j) * g.eval (y j)^2 := by
      convert hp using 1
      unfold b
      ring
    exact pos_of_mul_pos_left he (sq_nonneg _)
  by_cases hy : y j < s.x (i,j)
  · rw [ite_eq_left hy]
    convert pos_of_mul_pos_left hh (sub_pos.mpr hy).le using 1
    unfold b
    ring
  rw [ite_eq_right hy,mul_zero,add_zero,mul_neg]
  exact neg_pos.mpr (lt_of_not_ge fun hb => hh.not_ge
    (mul_nonpos_of_nonneg_of_nonpos hb (sub_nonpos.mpr (le_of_not_gt hy))))

theorem Marks.signs (h : Marks g s y) (u : Tag) :
    0 < sgn u.1 * (-g.eval (y true) + 2 *
      ((if y true < s.x u then g.eval (y true) else 0) +
       (if y false < s.x u then -g.eval (y true) else 0))) := by
  rcases u with ⟨i,_|_⟩
  · rw [ite_eq_left (h.left.2.trans (s.right i).1)]
    convert h.local_sign i false using 1
    simp only [slopeAt,Bool.false_eq_true,ite_false]
    ring
  rw [ite_eq_right ((s.left i).2.trans h.right.1).not_gt,add_zero]
  exact h.local_sign i true

def bump (s : Sites) (T : Polynomial ℝ) (m : ℕ) (a : ℝ) (g : Polynomial ℝ) :=
  C (amount a g (s.vanish^2*T) m) * T^m

theorem bump_eval (s : Sites) (T : Polynomial ℝ) (m : ℕ) (a : ℝ) (g : Polynomial ℝ) :
    s.vanish^(2*m) * bump s T m a g = concentrated a g (s.vanish^2*T) m := by
  rw [bump,concentrated,mul_left_comm,pow_mul,mul_pow]

structure Ridge (s : Sites) (g : Polynomial ℝ) (a : ℝ) (m : ℕ) (P : Polynomial ℝ) : Prop where
  nn : ∀ t ∈ unitSeg, 0 ≤ P.eval t
  ends : P.eval 0 = 0 ∧ P.eval 1 = 0
  mass_eq : mass g (s.vanish^(2*m)*P) 1 = a

theorem Central.ridge {T : Polynomial ℝ} {b : ℝ} (h : Central s g b a T) :
    ∀ᶠ m in atTop, Ridge s g a m (bump s T m a g) := by
  filter_upwards [h.main.event,eventually_gt_atTop 0] with m hm he
  refine ⟨fun t ht => ?_,by simp [bump,h.boundary.1,h.boundary.2,zero_pow he.ne'],?_⟩
  · rw [bump,eval_mul,eval_C,eval_pow]
    exact mul_nonneg hm.1.le (pow_nonneg (h.nonneg t ht) _)
  rw [bump_eval]
  exact hm.2

def AtSites (s : Sites) (g : Polynomial ℝ) (a : ℝ) (P : Polynomial ℝ) :=
  ∀ i : Tag, 0 < sgn i.1 * (-a + 2*mass g P (s.x i))

theorem Marks.select (h : Marks g s y) :
    ∃ (a : ℝ) (k : ℕ), a ≠ 0 ∧ ∀ᶠ m in atTop,
      ∃ P Q : Polynomial ℝ, Ridge s g a m P ∧ Ridge s g (-a) m Q ∧
        P.natDegree ≤ m*k ∧ Q.natDegree ≤ m*k ∧ AtSites s g a (s.vanish^(2*m)*(P+Q)) := by
  let a := g.eval (y true)
  obtain ⟨T,hT⟩ := h.center true (h.slope true)
  obtain ⟨U,hU⟩ := h.center false (h.slope false)
  change Central s g (y true) a T at hT
  change Central s g (y false) (-a) U at hU
  let P := fun m => bump s T m a g
  let Q := fun m => bump s U m (-a) g
  have hh : ∀ᶠ m : ℕ in atTop, AtSites s g a (s.vanish^(2*m)*(P m + Q m)) := by
    apply eventually_all.mpr
    intro i
    have hi := Ioo_subset_Icc_self (s.inside i)
    have ht := hT.main.cut hi (hT.side i)
    have hu := hU.main.cut hi (hU.side i)
    have hv := (((ht.add hu).const_mul 2).const_add (-a)).const_mul (sgn i.1)
    filter_upwards [hv.eventually (lt_mem_nhds (h.signs i))] with m hm
    dsimp only [P,Q]; rw [mul_add (s.vanish^(2*m)),mass_add,bump_eval,bump_eval]
    exact hm
  refine ⟨a,max T.natDegree U.natDegree,left_ne_zero_of_mul h.flip.ne,?_⟩
  filter_upwards [hT.ridge,hU.ridge,hh] with m ht hu hs
  exact ⟨_,_,ht,hu,(natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans
    (Nat.mul_le_mul_left _ (le_max_left _ _))),(natDegree_C_mul_le _ _).trans
    (natDegree_pow_le.trans (Nat.mul_le_mul_left _ (le_max_right _ _))),hs⟩

end
end SmalePugh.Proof.Nodes
end

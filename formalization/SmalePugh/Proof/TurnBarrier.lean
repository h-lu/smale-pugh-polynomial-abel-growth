module

public import SmalePugh.Proof.BothLegs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Logarithmic upper and lower barriers for the two turns
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Compress
open Support Support.Flow Support.Lens Support.Compression Support.Planar
@[expose] public section

namespace Turn

variable {r u v a b L c : ℝ}

theorem cubic_pos (hr : r ∈ Ioo (0:ℝ) 1) : 0 < cubic r :=
  mul_pos hr.1 (by nlinarith [hr.1,hr.2])

def quad (L c r : ℝ) := slope r + L*r + c

/-- A primitive of the perturbed logarithmic slope. -/
def pot (L c r : ℝ) :=
  (1-(L+c)/2)*Real.log (cubic r)+L*Real.log (1+r)+
    ((L+3*c)/2)*Real.log r

theorem pot_deriv (L c : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (pot L c) (quad L c r/cubic r) r := by
  have hr' := hr.1
  have hq := (cubic_pos hr).ne'
  have hs : 1+r ≠ 0 := by positivity
  convert ((((cubic_deriv r).log hq).const_mul (1-(L+c)/2)).add
    ((((hasDerivAt_id' r).const_add 1).log hs).const_mul L)).add
    (((hasDerivAt_id' r).log hr'.ne').const_mul ((L+3*c)/2)) using 1
  · rfl
  unfold quad
  field_simp
  unfold slope cubic
  ring

def Mild (L c : ℝ) := |L| < 1/4 ∧ |c| < 1/4

theorem quad_left (h : Mild L c) (hr : r ∈ Ioo (0:ℝ) 1) (hu : r ≤ 1/4) :
    0 < quad L c r := by
  unfold quad slope
  nlinarith [hr.1,(abs_lt.mp h.1).1,(abs_lt.mp h.2).1]

theorem quad_right (h : Mild L c) (hr : r ∈ Ioo (0:ℝ) 1) (hu : 3/4 ≤ r) :
    quad L c r < 0 := by
  unfold quad slope
  nlinarith [hr.1,hr.2,(abs_lt.mp h.1).2,(abs_lt.mp h.2).2]

theorem quad_strict (h : Mild L c) (hu : 1/4 ≤ u) (hv : u < v) :
    quad L c v < quad L c u := by
  unfold quad slope
  nlinarith [mul_pos (show 0 < 3*(u+v)-L by linarith [(abs_lt.mp h.1).2]) (sub_pos.mpr hv)]

theorem pot_unimodal (h : Mild L c) (ha : a ∈ Ioo (0:ℝ) 1) (hb : b ∈ Ioo (0:ℝ) 1)
    (hr : r ∈ Icc a b) : pot L c a ≤ pot L c r ∨ pot L c b ≤ pot L c r := by
  have hm : Icc a b ⊆ Ioo (0:ℝ) 1 := ordConnected_Ioo.out ha hb
  rcases le_total 0 (quad L c r) with hq|hq
  · left
    have hi : Icc a r ⊆ Ioo (0:ℝ) 1 := (Icc_subset_Icc_right hr.2).trans hm
    have ht : StrictMonoOn (pot L c) (Icc a r) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (fun t h => (pot_deriv _ _ (hi h)).continuousAt.continuousWithinAt)
      intro t ht
      have hu := hi (interior_subset ht)
      rw [interior_Icc] at ht
      rw [(pot_deriv L c hu).deriv]
      refine div_pos ?_ (cubic_pos hu)
      rcases le_total t (1/4) with he|he
      · exact quad_left h hu he
      exact hq.trans_lt (quad_strict h he ht.2)
    exact ht.monotoneOn (left_mem_Icc.mpr hr.1) (right_mem_Icc.mpr hr.1) hr.1
  right
  have hi : Icc r b ⊆ Ioo (0:ℝ) 1 := (Icc_subset_Icc_left hr.1).trans hm
  have ht : StrictAntiOn (pot L c) (Icc r b) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun t h => (pot_deriv _ _ (hi h)).continuousAt.continuousWithinAt)
    intro t ht
    have hu := hi (interior_subset ht)
    rw [interior_Icc] at ht
    rw [(pot_deriv L c hu).deriv]
    have hv : 1/4 ≤ r := le_of_not_gt fun he => (quad_left h (hm hr) he.le).not_ge hq
    exact div_neg_of_neg_of_pos ((quad_strict h hv ht.1).trans_le hq) (cubic_pos hu)
  exact ht.antitoneOn (left_mem_Icc.mpr hr.2) (right_mem_Icc.mpr hr.2) hr.2

theorem pot_floor (h : Mild L c) (ha : a ∈ Ioo (0:ℝ) 1) (hb : b ∈ Ioo (0:ℝ) 1)
    (hab : pot L c a ≤ pot L c b) (hr : r ∈ uIcc a b) : pot L c a ≤ pot L c r := by
  rcases mem_uIcc.mp hr with hr|hr
  · exact (pot_unimodal h ha hb hr).elim id hab.trans
  exact (pot_unimodal h hb ha hr).elim hab.trans id

end Turn

end
end SmalePugh.Proof.Compress
end

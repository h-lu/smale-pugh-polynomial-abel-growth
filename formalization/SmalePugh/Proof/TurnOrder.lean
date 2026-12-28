module

public import SmalePugh.Proof.TurnTrials
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Oriented radial sweeps between the three trial points
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Compress
open Support Support.Flow Support.Lens Support.Compression Support.Planar
@[expose] public section

namespace Turn

variable {o : Bool} {a b r s t u v ε z l e h C : ℝ}

def run (o : Bool) (a s : ℝ) := a + dir o*s
def length (o : Bool) (a b : ℝ) := dir o*(b-a)

@[simp] theorem run_zero (o : Bool) (a : ℝ) : run o a 0 = a := by simp [run]

@[simp] theorem run_length (o : Bool) (a b : ℝ) : run o a (length o a b) = b := by
  simp [run,length,sign_twice (dir_sign o)]

@[fun_prop] theorem run_cont (o : Bool) (a : ℝ) : Continuous (run o a) := by
  unfold run; fun_prop

theorem run_deriv (o : Bool) (a s : ℝ) : HasDerivAt (run o a) (dir o) s := by
  simpa only [mul_one] using! ((hasDerivAt_id' s).const_mul (dir o)).const_add a

theorem run_between (o : Bool) (a : ℝ) (hs : s ∈ Icc u v) :
    run o a s ∈ uIcc (run o a u) (run o a v) := by
  cases o <;> simp only [run,dir,Bool.false_eq_true,ite_false,ite_true,mem_uIcc]
  · right; constructor <;> linarith [hs.1,hs.2]
  left; constructor <;> linarith [hs.1,hs.2]

theorem run_mem (o : Bool) (hs : s ∈ Icc 0 (length o a b)) : run o a s ∈ uIcc a b := by
  simpa only [run_zero,run_length] using run_between o a hs

theorem run_tail (o : Bool) (hs : s ∈ Icc (length o a u) (length o a v)) :
    run o a s ∈ uIcc u v := by
  simpa only [run_length] using run_between o a hs

theorem window_span (hu : u ∈ window o) (hv : v ∈ window o) (hr : r ∈ uIcc u v) :
    r ∈ window o := by
  rw [window_Ioo] at *
  exact ordConnected_Ioo.uIcc_subset hu hv hr

theorem cubic_order (hu : u ∈ window o) (hv : v ∈ window o) :
    cubic v < cubic u ↔ 0 < length o u v := by
  have hc : Convex ℝ (window o) := by rw [window_Ioo]; exact convex_Ioo _ _
  cases o
  · have hm := strictMonoOn_of_deriv_pos hc cubic_cont.continuousOn (fun x hx => by
      rw [(cubic_deriv x).deriv]; exact slope_sign (o := false) (interior_subset hx))
    rw [hm.lt_iff_lt hv hu]
    simp [length,dir]
  have hm := strictAntiOn_of_deriv_neg hc cubic_cont.continuousOn (fun x hx => by
    rw [(cubic_deriv x).deriv]; exact slope_sign (o := true) (interior_subset hx))
  have ht : cubic v < cubic u ↔ u < v := ⟨fun h => lt_of_not_ge fun h' => h.not_ge (hm.antitoneOn hv hu h'),hm hu hv⟩
  rw [ht]
  simp [length,dir]

theorem cubic_between (hu : u ∈ window o) (hv : v ∈ window o) (hr : r ∈ uIcc u v)
    (hh : cubic v < cubic u) : cubic r ∈ Icc (cubic v) (cubic u) := by
  have hm := window_span hu hv hr
  have ho := (cubic_order hu hv).mp hh
  constructor
  · by_contra! hn
    have ht := (cubic_order hv hm).mp hn
    rcases mem_uIcc.mp hr with hr|hr <;> cases o <;> norm_num [length,dir] at * <;> linarith [hr.1,hr.2]
  · by_contra! hn
    have ht := (cubic_order hm hu).mp hn
    rcases mem_uIcc.mp hr with hr|hr <;> cases o <;> norm_num [length,dir] at * <;> linarith [hr.1,hr.2]

namespace Trials
variable (ht : Trials o l C e ε h z)
include ht

theorem start_inside : start o e h ∈ Ioo (0:ℝ) 1 :=
  ht.input.inside (mul_pos ht.epos ht.hpos)

theorem far_inside : far o e ε z ∈ Ioo (0:ℝ) 1 :=
  ht.late.inside (mul_pos ht.epos (low_pos ε ht.zpos))

theorem radial (hs : s ∈ Icc 0 (length o (start o e h) (far o e ε z))) :
    run o (start o e h) s ∈ Ioo (0:ℝ) 1 :=
  ordConnected_Ioo.uIcc_subset ht.start_inside ht.far_inside (run_mem o hs)

theorem first : 0 < length o (start o e h) (near o e ε z) := by
  have ha := window_bounds ht.input.1
  have hb := window_bounds ht.early.1
  cases o <;> norm_num [start,near,length,dir] at * <;> linarith [ha.1,ha.2,hb.1,hb.2]

theorem decrease : cubic (far o e ε z) < cubic (near o e ε z) := by
  rw [far,near,ht.late.2,ht.early.2]
  exact mul_lt_mul_of_pos_left (by linarith [margin_pos ht.eps ht.zpos]) ht.epos

theorem second : length o (start o e h) (near o e ε z) <
    length o (start o e h) (far o e ε z) := by
  have hm := (cubic_order ht.early.1 ht.late.1).mp ht.decrease
  unfold length at *
  unfold far near
  linarith

theorem close (hr : r ∈ uIcc (near o e ε z) (far o e ε z)) : |cubic r/e-z| < ε := by
  have hm := cubic_between ht.early.1 ht.late.1 hr ht.decrease
  rw [ht.late.2,ht.early.2] at hm
  have hd := margin_lt ht.eps z
  rw [abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt,lt_div_iff₀ ht.epos]
    exact lt_of_lt_of_le (by rw [mul_comm]; exact mul_lt_mul_of_pos_left (by linarith) ht.epos) hm.1
  rw [sub_lt_iff_lt_add,div_lt_iff₀ ht.epos]
  exact lt_of_le_of_lt hm.2 (by rw [mul_comm e]; exact mul_lt_mul_of_pos_right (by linarith) ht.epos)

end Trials
end Turn

end
end SmalePugh.Proof.Compress
end

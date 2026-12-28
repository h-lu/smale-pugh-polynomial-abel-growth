module

public import SmalePugh.Proof.ChartArea
public import SmalePugh.Proof.MomentsMixed
public import SmalePugh.Proof.MomentsHigher
public import SmalePugh.Proof.FoldedMoment
public import SmalePugh.Proof.Transport8
import Mathlib.Tactic.Linarith

/-!
# Reduction of the transport integral of index 1
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Cub
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Polynomial

theorem daccL (q w t : ℝ) :
    HasDerivAt (accL q w) (L.derivative.eval t * (primitive q w 0).eval t) t :=
  d_accum (F := fun t => L.derivative.eval t * (primitive q w 0).eval t) (by fun_prop) t

set_option maxHeartbeats 2000000 in
theorem integral1 (q w u n h s : ℝ) :
    S1 (C u * primitive q w 0) (C n * primitive q w 0 + C h*L) s =
      u*n/2*(primitive q w 0).eval s^2 + u*h*accL q w s := by
  let T := fun t : ℝ =>
      (n*u/2) * ((primitive q w 0).eval t^2) +
      (h*u) * accL q w t
  unfold S1
  rw [accum_start (T := T) (by fun_prop) ?_ ?_]
  · dsimp only [T]
    ring
  · simp [T,accL,(primitive_ends q w 0).1]
  · intro t
    have dR := (primitive q w 0).hasDerivAt t
    have dL := L.hasDerivAt t
    have dH := daccL q w t
    refine (((dR.fun_pow 2).const_mul (n*u/2))
      |>.fun_add (dH.const_mul (h*u))).congr_deriv ?_
    simp only [derivative_add,derivative_C_mul,eval_add,eval_mul,eval_C]
    ring

end
end SmalePugh.Proof.Cub
end

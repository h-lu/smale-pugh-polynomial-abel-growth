module

public import SmalePugh.Proof.ChartArea
public import SmalePugh.Proof.MomentsMixed
public import SmalePugh.Proof.MomentsHigher
public import SmalePugh.Proof.FoldedMoment
public import SmalePugh.Proof.Transport8
import Mathlib.Tactic.Linarith

/-!
# Reduction of the transport integral of index 4
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Cub
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Polynomial

def quotient4 (q w u n h : ℝ) : ℝ :=
  -2048*u*(1292*h*w - 323*n*q^2 + 15827*n*w^2 + 3724*q^2*u^2*w - 160524*u^2*w^3)/101846745

set_option maxHeartbeats 2000000 in
theorem integral4 (q w u n h : ℝ) :
    S4 (C u * primitive q w 0) (C n * primitive q w 0 + C h*L) 1 =
      q*(u*h)*quotient4 q w u n h := by
  let fr4 := fun t => L.derivative.eval t * ((primitive q w 0).eval t^4)
  have hr4 : Continuous fr4 := by unfold fr4; fun_prop
  have er4 : accum fr4 1 = -8192*q*w*(19*q^2 - 819*w^2)/2078505 := by
    exact moment_r4 q w
  let fm3 := fun t => L.derivative.eval t * ((primitive q w 0).eval t^3)
  have hm3 : Continuous fm3 := by unfold fm3; fun_prop
  have em3 : accum fm3 1 = 512*q*(q - 7*w)*(q + 7*w)/105105 := by
    change m 3 q w 0 = _
    rw [m3_zero]
    ring
  let fc2 := fun t => L.derivative.eval t * ((primitive q w 0).eval t^2 * L.eval t)
  have hc2 : Continuous fc2 := by unfold fc2; fun_prop
  have ec2 : accum fc2 1 = -4096*q*w/315315 := by
    exact moment_c2 q w
  let T := fun t : ℝ =>
      (n*u^4/5) * ((primitive q w 0).eval t^5) +
      (n^2*u^2/2) * ((primitive q w 0).eval t^4) +
      (2*h*n*u^2/3) * ((primitive q w 0).eval t^3*L.eval t) +
      (h*u^4) * accum fr4 t +
      (4*h*n*u^2/3) * accum fm3 t +
      (2*h^2*u^2) * accum fc2 t
  unfold S4
  rw [accum_start (T := T) (by fun_prop) ?_ ?_]
  · dsimp only [T]
    rw [er4,em3,ec2,(primitive_ends q w 0).2]
    unfold quotient4
    ring
  · simp [T,(primitive_ends q w 0).1]
  · intro t
    have dR := (primitive q w 0).hasDerivAt t
    have dL := L.hasDerivAt t
    refine (((dR.fun_pow 5).const_mul (n*u^4/5))
      |>.fun_add ((dR.fun_pow 4).const_mul (n^2*u^2/2))
      |>.fun_add (((dR.fun_pow 3).fun_mul dL).const_mul (2*h*n*u^2/3))
      |>.fun_add ((d_accum hr4 t).const_mul (h*u^4))
      |>.fun_add ((d_accum hm3 t).const_mul (4*h*n*u^2/3))
      |>.fun_add ((d_accum hc2 t).const_mul (2*h^2*u^2))).congr_deriv ?_
    simp only [derivative_add,derivative_C_mul,eval_add,eval_mul,eval_C,fr4,fm3,fc2]
    ring

end
end SmalePugh.Proof.Cub
end

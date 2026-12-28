module

public import SmalePugh.Proof.ChartArea
public import SmalePugh.Proof.MomentsMixed
public import SmalePugh.Proof.MomentsHigher
public import SmalePugh.Proof.FoldedMoment
public import SmalePugh.Proof.Transport8
import Mathlib.Tactic.Linarith

/-!
# Reduction of the transport integral of index 3
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Cub
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Polynomial

def quotient3 (q w u _n h : ℝ) : ℝ :=
  512*(13*h + 21*q^2*u^2 - 1029*u^2*w^2)/2207205

set_option maxHeartbeats 2000000 in
theorem integral3 (q w u n h : ℝ) :
    S3 (C u * primitive q w 0) (C n * primitive q w 0 + C h*L) 1 =
      q*(u*h)*quotient3 q w u n h := by
  let fm3 := fun t => L.derivative.eval t * ((primitive q w 0).eval t^3)
  have hm3 : Continuous fm3 := by unfold fm3; fun_prop
  have em3 : accum fm3 1 = 512*q*(q - 7*w)*(q + 7*w)/105105 := by
    change m 3 q w 0 = _
    rw [m3_zero]
    ring
  let fm2 := fun t => L.derivative.eval t * ((primitive q w 0).eval t^2)
  have hm2 : Continuous fm2 := by unfold fm2; fun_prop
  have em2 : accum fm2 1 = 0 := by
    simpa only [m,accum,intL,mul_zero] using d_moment q w 0
  let fc1 := fun t => L.derivative.eval t * ((primitive q w 0).eval t * L.eval t)
  have hc1 : Continuous fc1 := by unfold fc1; fun_prop
  have ec1 : accum fc1 1 = 512*q/169785 := by
    exact moment_c1 q w
  let T := fun t : ℝ =>
      (n*u^3/4) * ((primitive q w 0).eval t^4) +
      (n^2*u/3) * ((primitive q w 0).eval t^3) +
      (h*n*u/2) * ((primitive q w 0).eval t^2*L.eval t) +
      (h*u^3) * accum fm3 t +
      (h*n*u/2) * accum fm2 t +
      (h^2*u) * accum fc1 t
  unfold S3
  rw [accum_start (T := T) (by fun_prop) ?_ ?_]
  · dsimp only [T]
    rw [em3,em2,ec1,(primitive_ends q w 0).2]
    unfold quotient3
    ring
  · simp [T,(primitive_ends q w 0).1]
  · intro t
    have dR := (primitive q w 0).hasDerivAt t
    have dL := L.hasDerivAt t
    refine (((dR.fun_pow 4).const_mul (n*u^3/4))
      |>.fun_add ((dR.fun_pow 3).const_mul (n^2*u/3))
      |>.fun_add (((dR.fun_pow 2).fun_mul dL).const_mul (h*n*u/2))
      |>.fun_add ((d_accum hm3 t).const_mul (h*u^3))
      |>.fun_add ((d_accum hm2 t).const_mul (h*n*u/2))
      |>.fun_add ((d_accum hc1 t).const_mul (h^2*u))).congr_deriv ?_
    simp only [derivative_add,derivative_C_mul,eval_add,eval_mul,eval_C,fm3,fm2,fc1]
    ring

end
end SmalePugh.Proof.Cub
end

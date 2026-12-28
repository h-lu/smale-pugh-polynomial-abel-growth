module

public import SmalePugh.Proof.ChartArea
public import SmalePugh.Proof.MomentsMixed
public import SmalePugh.Proof.MomentsHigher
public import SmalePugh.Proof.FoldedMoment
public import SmalePugh.Proof.Transport8
import Mathlib.Tactic.Linarith

/-!
# Reduction of the transport integral of index 2
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Cub
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Polynomial

set_option maxHeartbeats 2000000 in
theorem integral2 (q w u n g h : ℝ) :
    S2 (C u * primitive q w 0 + C g*L) (C n * primitive q w 0 + C h*L) 1 =
      1024*g*q*(-g*n + h*u)/169785 := by
  let fm2 := fun t => L.derivative.eval t * ((primitive q w 0).eval t^2)
  have hm2 : Continuous fm2 := by unfold fm2; fun_prop
  have em2 : accum fm2 1 = 0 := by
    simpa only [m,accum,intL,mul_zero] using d_moment q w 0
  let fc1 := fun t => L.derivative.eval t * ((primitive q w 0).eval t * L.eval t)
  have hc1 : Continuous fc1 := by unfold fc1; fun_prop
  have ec1 : accum fc1 1 = 512*q/169785 := by
    exact moment_c1 q w
  let T := fun t : ℝ =>
      (n*u^2/3) * ((primitive q w 0).eval t^3) +
      (g*n*u) * ((primitive q w 0).eval t^2*L.eval t) +
      (g^2*n) * ((primitive q w 0).eval t*L.eval t^2) +
      (g^2*h/3) * (L.eval t^3) +
      (u*(-g*n + h*u)) * accum fm2 t +
      (2*g*(-g*n + h*u)) * accum fc1 t
  unfold S2
  rw [accum_start (T := T) (by fun_prop) ?_ ?_]
  · dsimp only [T]
    rw [em2,ec1,(primitive_ends q w 0).2,ml_end.2]
    ring
  · simp [T,(primitive_ends q w 0).1,ml_end.1]
  · intro t
    have dR := (primitive q w 0).hasDerivAt t
    have dL := L.hasDerivAt t
    refine (((dR.fun_pow 3).const_mul (n*u^2/3))
      |>.fun_add (((dR.fun_pow 2).fun_mul dL).const_mul (g*n*u))
      |>.fun_add ((dR.fun_mul (dL.fun_pow 2)).const_mul (g^2*n))
      |>.fun_add ((dL.fun_pow 3).const_mul (g^2*h/3))
      |>.fun_add ((d_accum hm2 t).const_mul (u*(-g*n + h*u)))
      |>.fun_add ((d_accum hc1 t).const_mul (2*g*(-g*n + h*u)))).congr_deriv ?_
    simp only [derivative_add,derivative_C_mul,eval_add,eval_mul,eval_C,fm2,fc1]
    ring

end
end SmalePugh.Proof.Cub
end

module

public import SmalePugh.Proof.ChartArea
public import SmalePugh.Proof.MomentsMixed
public import SmalePugh.Proof.MomentsHigher
public import SmalePugh.Proof.FoldedMoment
public import SmalePugh.Proof.Transport8
public import SmalePugh.Proof.Integral1
import Mathlib.Tactic.Linarith

/-!
# Reduction of the transport integral of index 5
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Cub
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Polynomial

def quotient5 (q w u n h : ℝ) : ℝ :=
  256*(2139552*h^2 - 26209512*h*n*w + 5579616*h*q^2*u^2 - 25749696*h*u^2*w^2 + 3276189*n^2*q^2 - 160533261*n^2*w^2 - 243422984*n*q^2*u^2*w + 10492811784*n*u^2*w^3 + 1081920*q^4*u^4 + 980760480*q^2*u^4*w^2 - 39812421600*u^4*w^4)/344343844845

set_option maxHeartbeats 2000000 in
theorem integral5 (q w u n h : ℝ) :
    S5 (C u * primitive q w 0) (C n * primitive q w 0 + C h*L) 1 =
      q*(u*h)*quotient5 q w u n h := by
  let fr5 := fun t => L.derivative.eval t * ((primitive q w 0).eval t^5)
  have hr5 : Continuous fr5 := by unfold fr5; fun_prop
  have er5 : accum fr5 1 = 8192*q*(46*q^4 + 41699*q^2*w^2 - 1692705*w^4)/468495027 := by
    exact moment_r5 q w
  let fr4 := fun t => L.derivative.eval t * ((primitive q w 0).eval t^4)
  have hr4 : Continuous fr4 := by unfold fr4; fun_prop
  have er4 : accum fr4 1 = -8192*q*w*(19*q^2 - 819*w^2)/2078505 := by
    exact moment_r4 q w
  let fc3 := fun t => L.derivative.eval t * ((primitive q w 0).eval t^3 * L.eval t)
  have hc3 : Continuous fc3 := by unfold fc3; fun_prop
  have ec3 : accum fc3 1 = 4096*q*(76*q^2 - 441*w^2)/237642405 := by
    exact moment_c3 q w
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
  have ha : Continuous (accL q w) := continuous_iff_continuousAt.mpr fun t => (daccL q w t).continuousAt
  let ffolded := fun t => L.derivative.eval t * ((primitive q w 0).eval t^2 * accL q w t)
  have hfolded : Continuous ffolded := by unfold ffolded; fun_prop
  have efolded : accum ffolded 1 = 4096*q*(38*q^2 + 637*w^2)/712927215 := by
    exact moment_folded q w
  let fd1 := fun t => L.derivative.eval t * ((primitive q w 0).eval t * L.eval t^2)
  have hd1 : Continuous fd1 := by unfold fd1; fun_prop
  have ed1 : accum fd1 1 = 16384*q/15450435 := by
    exact moment_d1 q w
  have hs : Continuous (S1 (C u * primitive q w 0) (C n * primitive q w 0 + C h*L)) := continuous_iff_continuousAt.mpr fun t => (dS1 _ _ t).continuousAt
  let T := fun t : ℝ =>
      (n*u^5/6) * ((primitive q w 0).eval t^6) +
      (7*n^2*u^3/10) * ((primitive q w 0).eval t^5) +
      (3*h*n*u^3/4) * ((primitive q w 0).eval t^4*L.eval t) +
      (3*n^3*u/8) * ((primitive q w 0).eval t^4) +
      (h*n^2*u) * ((primitive q w 0).eval t^3*L.eval t) +
      (h*n*u^3/3) * ((primitive q w 0).eval t^3*accL q w t) +
      (3*h^2*n*u/4) * ((primitive q w 0).eval t^2*L.eval t^2) +
      (h*u^5) * accum fr5 t +
      (29*h*n*u^3/12) * accum fr4 t +
      (3*h^2*u^3) * accum fc3 t +
      (h*n^2*u/2) * accum fm3 t +
      (3*h^2*n*u/2) * accum fc2 t +
      (h^2*u^3) * accum ffolded t +
      (3*h^3*u/2) * accum fd1 t
  unfold S5
  rw [accum_start (T := T) (by fun_prop) ?_ ?_]
  · dsimp only [T]
    rw [er5,er4,ec3,em3,ec2,efolded,ed1,(primitive_ends q w 0).2]
    unfold quotient5
    ring
  · simp [T,(primitive_ends q w 0).1]
  · intro t
    have dR := (primitive q w 0).hasDerivAt t
    have dL := L.hasDerivAt t
    have dH := daccL q w t
    refine (((dR.fun_pow 6).const_mul (n*u^5/6))
      |>.fun_add ((dR.fun_pow 5).const_mul (7*n^2*u^3/10))
      |>.fun_add (((dR.fun_pow 4).fun_mul dL).const_mul (3*h*n*u^3/4))
      |>.fun_add ((dR.fun_pow 4).const_mul (3*n^3*u/8))
      |>.fun_add (((dR.fun_pow 3).fun_mul dL).const_mul (h*n^2*u))
      |>.fun_add (((dR.fun_pow 3).fun_mul dH).const_mul (h*n*u^3/3))
      |>.fun_add (((dR.fun_pow 2).fun_mul (dL.fun_pow 2)).const_mul (3*h^2*n*u/4))
      |>.fun_add ((d_accum hr5 t).const_mul (h*u^5))
      |>.fun_add ((d_accum hr4 t).const_mul (29*h*n*u^3/12))
      |>.fun_add ((d_accum hc3 t).const_mul (3*h^2*u^3))
      |>.fun_add ((d_accum hm3 t).const_mul (h*n^2*u/2))
      |>.fun_add ((d_accum hc2 t).const_mul (3*h^2*n*u/2))
      |>.fun_add ((d_accum hfolded t).const_mul (h^2*u^3))
      |>.fun_add ((d_accum hd1 t).const_mul (3*h^3*u/2))).congr_deriv ?_
    simp only [derivative_add,derivative_C_mul,eval_add,eval_mul,eval_C,integral1,fr5,fr4,fc3,fm3,fc2,ffolded,fd1]
    ring

end
end SmalePugh.Proof.Cub
end

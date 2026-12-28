module

public import SmalePugh.Proof.Variation7
import Mathlib.Tactic.Linarith

/-!
# First variation of the coefficient of order 8
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Cub
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Polynomial

open Inverse
variable {Q : Polynomial ℝ}

set_option maxHeartbeats 1500000 in
theorem baseJet8 (u : ℝ) (hQ : Moments.ends (-1) Q) :
    jet (pencil Q u 0) 8 = fun t =>
      (-u^7)*(Q.eval t^7) +
      (223*u^5/20)*(Q.eval t^6) +
      (-413*u^3/15)*(Q.eval t^5) +
      (105*u/8)*(Q.eval t^4) := by
  apply realize_jet (j := 6)
  · simp [hQ.1]
  intro t
  have dQ := Q.hasDerivAt t
  refine (((dQ.fun_pow 7).const_mul (-u^7))
      |>.fun_add ((dQ.fun_pow 6).const_mul (223*u^5/20))
      |>.fun_add ((dQ.fun_pow 5).const_mul (-413*u^3/15))
      |>.fun_add ((dQ.fun_pow 4).const_mul (105*u/8))).congr_deriv ?_
  rw [force,show (6:ℕ)+1 = 7 from rfl,baseJet6 u hQ,baseJet7 u hQ,pencil_a,pencil_b]
  ring

set_option maxHeartbeats 1500000 in
theorem variation8 (u : ℝ) (hQ : Moments.ends (-1) Q) :
    response Q u 0 8 = fun t =>
      (-7*u^6)*(Q.eval t^6*part Q 0 t) +
      (459*u^4/10)*(Q.eval t^5*part Q 0 t) +
      (-695*u^2/12)*(Q.eval t^4*part Q 0 t) +
      (35*u^4)*(Q.eval t^4*part Q 1 t) +
      (8)*(Q.eval t^3*part Q 0 t) +
      (-214*u^2/3)*(Q.eval t^3*part Q 1 t) +
      (-35*u^4)*(Q.eval t^3*part Q 2 t) +
      (12)*(Q.eval t^2*part Q 1 t) +
      (43*u^2)*(Q.eval t^2*part Q 2 t) +
      (21*u^4)*(Q.eval t^2*part Q 3 t) +
      (-3)*(Q.eval t*part Q 2 t) +
      (-46*u^2/3)*(Q.eval t*part Q 3 t) +
      (-7*u^4)*(Q.eval t*part Q 4 t) +
      (1/2)*(part Q 3 t) +
      (29*u^2/12)*(part Q 4 t) +
      (u^4)*(part Q 5 t) := by
  apply realize_response (j := 6)
  · simp [hQ.1]
  intro t
  have dQ := Q.hasDerivAt t
  refine ((((dQ.fun_pow 6).fun_mul (dpart Q 0 t)).const_mul (-7*u^6))
      |>.fun_add (((dQ.fun_pow 5).fun_mul (dpart Q 0 t)).const_mul (459*u^4/10))
      |>.fun_add (((dQ.fun_pow 4).fun_mul (dpart Q 0 t)).const_mul (-695*u^2/12))
      |>.fun_add (((dQ.fun_pow 4).fun_mul (dpart Q 1 t)).const_mul (35*u^4))
      |>.fun_add (((dQ.fun_pow 3).fun_mul (dpart Q 0 t)).const_mul (8))
      |>.fun_add (((dQ.fun_pow 3).fun_mul (dpart Q 1 t)).const_mul (-214*u^2/3))
      |>.fun_add (((dQ.fun_pow 3).fun_mul (dpart Q 2 t)).const_mul (-35*u^4))
      |>.fun_add (((dQ.fun_pow 2).fun_mul (dpart Q 1 t)).const_mul (12))
      |>.fun_add (((dQ.fun_pow 2).fun_mul (dpart Q 2 t)).const_mul (43*u^2))
      |>.fun_add (((dQ.fun_pow 2).fun_mul (dpart Q 3 t)).const_mul (21*u^4))
      |>.fun_add ((dQ.fun_mul (dpart Q 2 t)).const_mul (-3))
      |>.fun_add ((dQ.fun_mul (dpart Q 3 t)).const_mul (-46*u^2/3))
      |>.fun_add ((dQ.fun_mul (dpart Q 4 t)).const_mul (-7*u^4))
      |>.fun_add ((dpart Q 3 t).const_mul (1/2))
      |>.fun_add ((dpart Q 4 t).const_mul (29*u^2/12))
      |>.fun_add ((dpart Q 5 t).const_mul (u^4))).congr_deriv ?_
  rw [sourceTerm,show (6:ℕ)+1 = 7 from rfl,variation6 u hQ,variation7 u hQ,baseJet7 u hQ]
  ring

theorem variation_end8 (u : ℝ) (hQ : Moments.ends (-1) Q) :
    response Q u 0 8 1 = part Q 3 1/2 + 29*part Q 4 1*u^2/12 + part Q 5 1*u^4 := by
  simp [variation8 u hQ,hQ.2]
  ring

end
end SmalePugh.Proof.Cub
end

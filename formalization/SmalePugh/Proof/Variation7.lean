module

public import SmalePugh.Proof.Variation6
import Mathlib.Tactic.Linarith

/-!
# First variation of the coefficient of order 7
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
theorem baseJet7 (u : ℝ) (hQ : Moments.ends (-1) Q) :
    jet (pencil Q u 0) 7 = fun t =>
      (u^6)*(Q.eval t^6) +
      (-87*u^4/10)*(Q.eval t^5) +
      (85*u^2/6)*(Q.eval t^4) +
      (-5/2)*(Q.eval t^3) := by
  apply realize_jet (j := 5)
  · simp [hQ.1]
  intro t
  have dQ := Q.hasDerivAt t
  refine (((dQ.fun_pow 6).const_mul (u^6))
      |>.fun_add ((dQ.fun_pow 5).const_mul (-87*u^4/10))
      |>.fun_add ((dQ.fun_pow 4).const_mul (85*u^2/6))
      |>.fun_add ((dQ.fun_pow 3).const_mul (-5/2))).congr_deriv ?_
  rw [force,show (5:ℕ)+1 = 6 from rfl,baseJet5 u hQ,baseJet6 u hQ,pencil_a,pencil_b]
  ring

set_option maxHeartbeats 1500000 in
theorem variation7 (u : ℝ) (hQ : Moments.ends (-1) Q) :
    response Q u 0 7 = fun t =>
      (6*u^5)*(Q.eval t^5*part Q 0 t) +
      (-57*u^3/2)*(Q.eval t^4*part Q 0 t) +
      (59*u/3)*(Q.eval t^3*part Q 0 t) +
      (-20*u^3)*(Q.eval t^3*part Q 1 t) +
      (22*u)*(Q.eval t^2*part Q 1 t) +
      (15*u^3)*(Q.eval t^2*part Q 2 t) +
      (-8*u)*(Q.eval t*part Q 2 t) +
      (-6*u^3)*(Q.eval t*part Q 3 t) +
      (4*u/3)*(part Q 3 t) +
      (u^3)*(part Q 4 t) := by
  apply realize_response (j := 5)
  · simp [hQ.1]
  intro t
  have dQ := Q.hasDerivAt t
  refine ((((dQ.fun_pow 5).fun_mul (dpart Q 0 t)).const_mul (6*u^5))
      |>.fun_add (((dQ.fun_pow 4).fun_mul (dpart Q 0 t)).const_mul (-57*u^3/2))
      |>.fun_add (((dQ.fun_pow 3).fun_mul (dpart Q 0 t)).const_mul (59*u/3))
      |>.fun_add (((dQ.fun_pow 3).fun_mul (dpart Q 1 t)).const_mul (-20*u^3))
      |>.fun_add (((dQ.fun_pow 2).fun_mul (dpart Q 1 t)).const_mul (22*u))
      |>.fun_add (((dQ.fun_pow 2).fun_mul (dpart Q 2 t)).const_mul (15*u^3))
      |>.fun_add ((dQ.fun_mul (dpart Q 2 t)).const_mul (-8*u))
      |>.fun_add ((dQ.fun_mul (dpart Q 3 t)).const_mul (-6*u^3))
      |>.fun_add ((dpart Q 3 t).const_mul (4*u/3))
      |>.fun_add ((dpart Q 4 t).const_mul (u^3))).congr_deriv ?_
  rw [sourceTerm,show (5:ℕ)+1 = 6 from rfl,variation5 u hQ,variation6 u hQ,baseJet6 u hQ]
  ring

theorem variation_end7 (u : ℝ) (hQ : Moments.ends (-1) Q) :
    response Q u 0 7 1 = 4*part Q 3 1*u/3 + part Q 4 1*u^3 := by
  simp [variation7 u hQ,hQ.2]
  ring

end
end SmalePugh.Proof.Cub
end

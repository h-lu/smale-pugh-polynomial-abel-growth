module

public import SmalePugh.Proof.Variation8
import Mathlib.Tactic.Linarith

/-!
# First variation of the coefficient of order 9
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
theorem baseJet9 (u : ℝ) (hQ : Moments.ends (-1) Q) :
    jet (pencil Q u 0) 9 = fun t =>
      (u^8)*(Q.eval t^8) +
      (-481*u^6/35)*(Q.eval t^7) +
      (1687*u^4/36)*(Q.eval t^6) +
      (-245*u^2/6)*(Q.eval t^5) +
      (35/8)*(Q.eval t^4) := by
  apply realize_jet (j := 7)
  · simp [hQ.1]
  intro t
  have dQ := Q.hasDerivAt t
  refine (((dQ.fun_pow 8).const_mul (u^8))
      |>.fun_add ((dQ.fun_pow 7).const_mul (-481*u^6/35))
      |>.fun_add ((dQ.fun_pow 6).const_mul (1687*u^4/36))
      |>.fun_add ((dQ.fun_pow 5).const_mul (-245*u^2/6))
      |>.fun_add ((dQ.fun_pow 4).const_mul (35/8))).congr_deriv ?_
  rw [force,show (7:ℕ)+1 = 8 from rfl,baseJet7 u hQ,baseJet8 u hQ,pencil_a,pencil_b]
  ring

set_option maxHeartbeats 1500000 in
theorem variation9 (u : ℝ) (hQ : Moments.ends (-1) Q) :
    response Q u 0 9 = fun t =>
      (8*u^7)*(Q.eval t^7*part Q 0 t) +
      (-341*u^5/5)*(Q.eval t^6*part Q 0 t) +
      (3977*u^3/30)*(Q.eval t^5*part Q 0 t) +
      (-56*u^5)*(Q.eval t^5*part Q 1 t) +
      (-605*u/12)*(Q.eval t^4*part Q 0 t) +
      (533*u^3/3)*(Q.eval t^4*part Q 1 t) +
      (70*u^5)*(Q.eval t^4*part Q 2 t) +
      (-250*u/3)*(Q.eval t^3*part Q 1 t) +
      (-449*u^3/3)*(Q.eval t^3*part Q 2 t) +
      (-56*u^5)*(Q.eval t^3*part Q 3 t) +
      (40*u)*(Q.eval t^2*part Q 2 t) +
      (247*u^3/3)*(Q.eval t^2*part Q 3 t) +
      (28*u^5)*(Q.eval t^2*part Q 4 t) +
      (-40*u/3)*(Q.eval t*part Q 3 t) +
      (-79*u^3/3)*(Q.eval t*part Q 4 t) +
      (-8*u^5)*(Q.eval t*part Q 5 t) +
      (25*u/12)*(part Q 4 t) +
      (37*u^3/10)*(part Q 5 t) +
      (u^5)*(part Q 6 t) := by
  apply realize_response (j := 7)
  · simp [hQ.1]
  intro t
  have dQ := Q.hasDerivAt t
  refine ((((dQ.fun_pow 7).fun_mul (dpart Q 0 t)).const_mul (8*u^7))
      |>.fun_add (((dQ.fun_pow 6).fun_mul (dpart Q 0 t)).const_mul (-341*u^5/5))
      |>.fun_add (((dQ.fun_pow 5).fun_mul (dpart Q 0 t)).const_mul (3977*u^3/30))
      |>.fun_add (((dQ.fun_pow 5).fun_mul (dpart Q 1 t)).const_mul (-56*u^5))
      |>.fun_add (((dQ.fun_pow 4).fun_mul (dpart Q 0 t)).const_mul (-605*u/12))
      |>.fun_add (((dQ.fun_pow 4).fun_mul (dpart Q 1 t)).const_mul (533*u^3/3))
      |>.fun_add (((dQ.fun_pow 4).fun_mul (dpart Q 2 t)).const_mul (70*u^5))
      |>.fun_add (((dQ.fun_pow 3).fun_mul (dpart Q 1 t)).const_mul (-250*u/3))
      |>.fun_add (((dQ.fun_pow 3).fun_mul (dpart Q 2 t)).const_mul (-449*u^3/3))
      |>.fun_add (((dQ.fun_pow 3).fun_mul (dpart Q 3 t)).const_mul (-56*u^5))
      |>.fun_add (((dQ.fun_pow 2).fun_mul (dpart Q 2 t)).const_mul (40*u))
      |>.fun_add (((dQ.fun_pow 2).fun_mul (dpart Q 3 t)).const_mul (247*u^3/3))
      |>.fun_add (((dQ.fun_pow 2).fun_mul (dpart Q 4 t)).const_mul (28*u^5))
      |>.fun_add ((dQ.fun_mul (dpart Q 3 t)).const_mul (-40*u/3))
      |>.fun_add ((dQ.fun_mul (dpart Q 4 t)).const_mul (-79*u^3/3))
      |>.fun_add ((dQ.fun_mul (dpart Q 5 t)).const_mul (-8*u^5))
      |>.fun_add ((dpart Q 4 t).const_mul (25*u/12))
      |>.fun_add ((dpart Q 5 t).const_mul (37*u^3/10))
      |>.fun_add ((dpart Q 6 t).const_mul (u^5))).congr_deriv ?_
  rw [sourceTerm,show (7:ℕ)+1 = 8 from rfl,variation7 u hQ,variation8 u hQ,baseJet8 u hQ]
  ring

theorem variation_end9 (u : ℝ) (hQ : Moments.ends (-1) Q) :
    response Q u 0 9 1 = 25*part Q 4 1*u/12 + 37*part Q 5 1*u^3/10 + part Q 6 1*u^5 := by
  simp [variation9 u hQ,hQ.2]
  ring

end
end SmalePugh.Proof.Cub
end

module

public import SmalePugh.Proof.Variation9
import Mathlib.Tactic.Linarith

/-!
# First variation of the coefficient of order 10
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
theorem variation10 (u : ℝ) (hQ : Moments.ends (-1) Q) :
    response Q u 0 10 = fun t =>
      (-9*u^8)*(Q.eval t^8*part Q 0 t) +
      (3349*u^6/35)*(Q.eval t^7*part Q 0 t) +
      (-5201*u^4/20)*(Q.eval t^6*part Q 0 t) +
      (84*u^6)*(Q.eval t^6*part Q 1 t) +
      (2201*u^2/12)*(Q.eval t^5*part Q 0 t) +
      (-1879*u^4/5)*(Q.eval t^5*part Q 1 t) +
      (-126*u^6)*(Q.eval t^5*part Q 2 t) +
      (-16)*(Q.eval t^4*part Q 0 t) +
      (1981*u^2/6)*(Q.eval t^4*part Q 1 t) +
      (1627*u^4/4)*(Q.eval t^4*part Q 2 t) +
      (126*u^6)*(Q.eval t^4*part Q 3 t) +
      (-32)*(Q.eval t^3*part Q 1 t) +
      (-704*u^2/3)*(Q.eval t^3*part Q 2 t) +
      (-303*u^4)*(Q.eval t^3*part Q 3 t) +
      (-84*u^6)*(Q.eval t^3*part Q 4 t) +
      (12)*(Q.eval t^2*part Q 2 t) +
      (364*u^2/3)*(Q.eval t^2*part Q 3 t) +
      (293*u^4/2)*(Q.eval t^2*part Q 4 t) +
      (36*u^6)*(Q.eval t^2*part Q 5 t) +
      (-4)*(Q.eval t*part Q 3 t) +
      (-457*u^2/12)*(Q.eval t*part Q 4 t) +
      (-413*u^4/10)*(Q.eval t*part Q 5 t) +
      (-9*u^6)*(Q.eval t*part Q 6 t) +
      (5/8)*(part Q 4 t) +
      (16*u^2/3)*(part Q 5 t) +
      (103*u^4/20)*(part Q 6 t) +
      (u^6)*(part Q 7 t) := by
  apply realize_response (j := 8)
  · simp [hQ.1]
  intro t
  have dQ := Q.hasDerivAt t
  refine ((((dQ.fun_pow 8).fun_mul (dpart Q 0 t)).const_mul (-9*u^8))
      |>.fun_add (((dQ.fun_pow 7).fun_mul (dpart Q 0 t)).const_mul (3349*u^6/35))
      |>.fun_add (((dQ.fun_pow 6).fun_mul (dpart Q 0 t)).const_mul (-5201*u^4/20))
      |>.fun_add (((dQ.fun_pow 6).fun_mul (dpart Q 1 t)).const_mul (84*u^6))
      |>.fun_add (((dQ.fun_pow 5).fun_mul (dpart Q 0 t)).const_mul (2201*u^2/12))
      |>.fun_add (((dQ.fun_pow 5).fun_mul (dpart Q 1 t)).const_mul (-1879*u^4/5))
      |>.fun_add (((dQ.fun_pow 5).fun_mul (dpart Q 2 t)).const_mul (-126*u^6))
      |>.fun_add (((dQ.fun_pow 4).fun_mul (dpart Q 0 t)).const_mul (-16))
      |>.fun_add (((dQ.fun_pow 4).fun_mul (dpart Q 1 t)).const_mul (1981*u^2/6))
      |>.fun_add (((dQ.fun_pow 4).fun_mul (dpart Q 2 t)).const_mul (1627*u^4/4))
      |>.fun_add (((dQ.fun_pow 4).fun_mul (dpart Q 3 t)).const_mul (126*u^6))
      |>.fun_add (((dQ.fun_pow 3).fun_mul (dpart Q 1 t)).const_mul (-32))
      |>.fun_add (((dQ.fun_pow 3).fun_mul (dpart Q 2 t)).const_mul (-704*u^2/3))
      |>.fun_add (((dQ.fun_pow 3).fun_mul (dpart Q 3 t)).const_mul (-303*u^4))
      |>.fun_add (((dQ.fun_pow 3).fun_mul (dpart Q 4 t)).const_mul (-84*u^6))
      |>.fun_add (((dQ.fun_pow 2).fun_mul (dpart Q 2 t)).const_mul (12))
      |>.fun_add (((dQ.fun_pow 2).fun_mul (dpart Q 3 t)).const_mul (364*u^2/3))
      |>.fun_add (((dQ.fun_pow 2).fun_mul (dpart Q 4 t)).const_mul (293*u^4/2))
      |>.fun_add (((dQ.fun_pow 2).fun_mul (dpart Q 5 t)).const_mul (36*u^6))
      |>.fun_add ((dQ.fun_mul (dpart Q 3 t)).const_mul (-4))
      |>.fun_add ((dQ.fun_mul (dpart Q 4 t)).const_mul (-457*u^2/12))
      |>.fun_add ((dQ.fun_mul (dpart Q 5 t)).const_mul (-413*u^4/10))
      |>.fun_add ((dQ.fun_mul (dpart Q 6 t)).const_mul (-9*u^6))
      |>.fun_add ((dpart Q 4 t).const_mul (5/8))
      |>.fun_add ((dpart Q 5 t).const_mul (16*u^2/3))
      |>.fun_add ((dpart Q 6 t).const_mul (103*u^4/20))
      |>.fun_add ((dpart Q 7 t).const_mul (u^6))).congr_deriv ?_
  rw [sourceTerm,show (8:ℕ)+1 = 9 from rfl,variation8 u hQ,variation9 u hQ,baseJet9 u hQ]
  ring

theorem variation_end10 (u : ℝ) (hQ : Moments.ends (-1) Q) :
    response Q u 0 10 1 = 5*part Q 4 1/8 + 16*part Q 5 1*u^2/3 + 103*part Q 6 1*u^4/20 + part Q 7 1*u^6 := by
  simp [variation10 u hQ,hQ.2]
  ring

end
end SmalePugh.Proof.Cub
end

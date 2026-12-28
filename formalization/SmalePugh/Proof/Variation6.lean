module

public import SmalePugh.Proof.Variation5
import Mathlib.Tactic.Linarith

/-!
# First variation of the coefficient of order 6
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
theorem baseJet6 (u : ℝ) (hQ : Moments.ends (-1) Q) :
    jet (pencil Q u 0) 6 = fun t =>
      (-u^5)*(Q.eval t^5) +
      (77*u^3/12)*(Q.eval t^4) +
      (-35*u/6)*(Q.eval t^3) := by
  apply realize_jet (j := 4)
  · simp [hQ.1]
  intro t
  have dQ := Q.hasDerivAt t
  refine (((dQ.fun_pow 5).const_mul (-u^5))
      |>.fun_add ((dQ.fun_pow 4).const_mul (77*u^3/12))
      |>.fun_add ((dQ.fun_pow 3).const_mul (-35*u/6))).congr_deriv ?_
  rw [force,show (4:ℕ)+1 = 5 from rfl,baseJet4 u hQ,baseJet5 u hQ,pencil_a,pencil_b]
  ring

set_option maxHeartbeats 1500000 in
theorem variation6 (u : ℝ) (hQ : Moments.ends (-1) Q) :
    response Q u 0 6 = fun t =>
      (-5*u^4)*(Q.eval t^4*part Q 0 t) +
      (47*u^2/3)*(Q.eval t^3*part Q 0 t) +
      (-4)*(Q.eval t^2*part Q 0 t) +
      (10*u^2)*(Q.eval t^2*part Q 1 t) +
      (-4)*(Q.eval t*part Q 1 t) +
      (-5*u^2)*(Q.eval t*part Q 2 t) +
      (1/2)*(part Q 2 t) +
      (u^2)*(part Q 3 t) := by
  apply realize_response (j := 4)
  · simp [hQ.1]
  intro t
  have dQ := Q.hasDerivAt t
  refine ((((dQ.fun_pow 4).fun_mul (dpart Q 0 t)).const_mul (-5*u^4))
      |>.fun_add (((dQ.fun_pow 3).fun_mul (dpart Q 0 t)).const_mul (47*u^2/3))
      |>.fun_add (((dQ.fun_pow 2).fun_mul (dpart Q 0 t)).const_mul (-4))
      |>.fun_add (((dQ.fun_pow 2).fun_mul (dpart Q 1 t)).const_mul (10*u^2))
      |>.fun_add ((dQ.fun_mul (dpart Q 1 t)).const_mul (-4))
      |>.fun_add ((dQ.fun_mul (dpart Q 2 t)).const_mul (-5*u^2))
      |>.fun_add ((dpart Q 2 t).const_mul (1/2))
      |>.fun_add ((dpart Q 3 t).const_mul (u^2))).congr_deriv ?_
  rw [sourceTerm,show (4:ℕ)+1 = 5 from rfl,variation4 u hQ,variation5 u hQ,baseJet5 u hQ]
  ring

theorem variation_end6 (u : ℝ) (hQ : Moments.ends (-1) Q) :
    response Q u 0 6 1 = part Q 2 1/2 + part Q 3 1*u^2 := by
  simp [variation6 u hQ,hQ.2]
  ring

end
end SmalePugh.Proof.Cub
end

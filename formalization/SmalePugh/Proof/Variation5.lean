module

public import SmalePugh.Proof.Variation4
import Mathlib.Tactic.Linarith

/-!
# First variation of the coefficient of order 5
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
theorem baseJet5 (u : ℝ) (hQ : Moments.ends (-1) Q) :
    jet (pencil Q u 0) 5 = fun t =>
      (u^4)*(Q.eval t^4) +
      (-13*u^2/3)*(Q.eval t^3) +
      (3/2)*(Q.eval t^2) := by
  apply realize_jet (j := 3)
  · simp [hQ.1]
  intro t
  have dQ := Q.hasDerivAt t
  refine (((dQ.fun_pow 4).const_mul (u^4))
      |>.fun_add ((dQ.fun_pow 3).const_mul (-13*u^2/3))
      |>.fun_add ((dQ.fun_pow 2).const_mul (3/2))).congr_deriv ?_
  rw [force,show (3:ℕ)+1 = 4 from rfl,baseJet3 u hQ,baseJet4 u hQ,pencil_a,pencil_b]
  ring

set_option maxHeartbeats 1500000 in
theorem variation5 (u : ℝ) (hQ : Moments.ends (-1) Q) :
    response Q u 0 5 = fun t =>
      (4*u^3)*(Q.eval t^3*part Q 0 t) +
      (-7*u)*(Q.eval t^2*part Q 0 t) +
      (-4*u)*(Q.eval t*part Q 1 t) +
      (u)*(part Q 2 t) := by
  apply realize_response (j := 3)
  · simp [hQ.1]
  intro t
  have dQ := Q.hasDerivAt t
  refine ((((dQ.fun_pow 3).fun_mul (dpart Q 0 t)).const_mul (4*u^3))
      |>.fun_add (((dQ.fun_pow 2).fun_mul (dpart Q 0 t)).const_mul (-7*u))
      |>.fun_add ((dQ.fun_mul (dpart Q 1 t)).const_mul (-4*u))
      |>.fun_add ((dpart Q 2 t).const_mul (u))).congr_deriv ?_
  rw [sourceTerm,show (3:ℕ)+1 = 4 from rfl,variation3 u hQ,variation4 u hQ,baseJet4 u hQ]
  ring

theorem variation_end5 (u : ℝ) (hQ : Moments.ends (-1) Q) :
    response Q u 0 5 1 = part Q 2 1*u := by
  simp [variation5 u hQ,hQ.2]
  ring

end
end SmalePugh.Proof.Cub
end

module

public import SmalePugh.Proof.Variation3
import Mathlib.Tactic.Linarith

/-!
# First variation of the coefficient of order 4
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
theorem baseJet4 (u : ℝ) (hQ : Moments.ends (-1) Q) :
    jet (pencil Q u 0) 4 = fun t =>
      (-u^3)*(Q.eval t^3) +
      (5*u/2)*(Q.eval t^2) := by
  apply realize_jet (j := 2)
  · simp [hQ.1]
  intro t
  have dQ := Q.hasDerivAt t
  refine (((dQ.fun_pow 3).const_mul (-u^3))
      |>.fun_add ((dQ.fun_pow 2).const_mul (5*u/2))).congr_deriv ?_
  rw [force,show (2:ℕ)+1 = 3 from rfl,baseJet2 u hQ,baseJet3 u hQ,pencil_a,pencil_b]
  ring

set_option maxHeartbeats 1500000 in
theorem variation4 (u : ℝ) (hQ : Moments.ends (-1) Q) :
    response Q u 0 4 = fun t =>
      (-3*u^2)*(Q.eval t^2*part Q 0 t) +
      (2)*(Q.eval t*part Q 0 t) +
      part Q 1 t := by
  apply realize_response (j := 2)
  · simp [hQ.1]
  intro t
  have dQ := Q.hasDerivAt t
  refine ((((dQ.fun_pow 2).fun_mul (dpart Q 0 t)).const_mul (-3*u^2))
      |>.fun_add ((dQ.fun_mul (dpart Q 0 t)).const_mul (2))
      |>.fun_add (dpart Q 1 t)).congr_deriv ?_
  rw [sourceTerm,show (2:ℕ)+1 = 3 from rfl,variation2 u hQ,variation3 u hQ,baseJet3 u hQ]
  ring

theorem variation_end4 (u : ℝ) (hQ : Moments.ends (-1) Q) :
    response Q u 0 4 1 = part Q 1 1 := by
  simp [variation4 u hQ,hQ.2]

end
end SmalePugh.Proof.Cub
end

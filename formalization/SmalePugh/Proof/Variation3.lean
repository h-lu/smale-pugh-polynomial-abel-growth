module

public import SmalePugh.Proof.Variation2
import Mathlib.Tactic.Linarith

/-!
# First variation of the coefficient of order 3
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
theorem baseJet3 (u : ℝ) (hQ : Moments.ends (-1) Q) :
    jet (pencil Q u 0) 3 = fun t =>
      (u^2)*(Q.eval t^2) +
      (-1)*(Q.eval t) := by
  apply realize_jet (j := 1)
  · simp [hQ.1]
  intro t
  have dQ := Q.hasDerivAt t
  refine (((dQ.fun_pow 2).const_mul (u^2))
      |>.fun_add (dQ.const_mul (-1))).congr_deriv ?_
  rw [force,show (1:ℕ)+1 = 2 from rfl,baseJet2 u hQ,pencil_a,pencil_b,jet]
  ring

set_option maxHeartbeats 1500000 in
theorem variation3 (u : ℝ) (hQ : Moments.ends (-1) Q) :
    response Q u 0 3 = fun t =>
      (2*u)*(Q.eval t*part Q 0 t) := by
  apply realize_response (j := 1)
  · simp [hQ.1]
  intro t
  have dQ := Q.hasDerivAt t
  refine (((dQ.fun_mul (dpart Q 0 t)).const_mul (2*u))
).congr_deriv ?_
  rw [sourceTerm,show (1:ℕ)+1 = 2 from rfl,variation2 u hQ,baseJet2 u hQ,response]
  ring

end
end SmalePugh.Proof.Cub
end

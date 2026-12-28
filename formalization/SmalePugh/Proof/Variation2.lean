module

public import SmalePugh.Proof.PartialPowers
import Mathlib.Tactic.Linarith

/-!
# First variation of the coefficient of order 2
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
theorem baseJet2 (u : ℝ) (hQ : Moments.ends (-1) Q) :
    jet (pencil Q u 0) 2 = fun t =>
      (-u)*(Q.eval t) := by
  apply realize_jet (j := 0)
  · simp [hQ.1]
  intro t
  have dQ := Q.hasDerivAt t
  refine ((dQ.const_mul (-u))).congr_deriv ?_
  rw [force,show (0:ℕ)+1 = 1 from rfl,pencil_a,pencil_b,jet,jet]
  ring

set_option maxHeartbeats 1500000 in
theorem variation2 (u : ℝ) (_hQ : Moments.ends (-1) Q) :
    response Q u 0 2 = fun t =>
      (-1)*(part Q 0 t) := by
  apply realize_response (j := 0)
  · simp
  intro t
  refine (((dpart Q 0 t).const_mul (-1))).congr_deriv ?_
  rw [sourceTerm,show (0:ℕ)+1 = 1 from rfl,jet,response,response]
  ring

end
end SmalePugh.Proof.Cub
end

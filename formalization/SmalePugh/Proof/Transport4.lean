module

public import SmalePugh.Proof.JetMoments
import Mathlib.Tactic.Linarith

/-!
# The inverse transport coefficient of order 4
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Cub
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Polynomial

open Inverse
variable {P Q : Polynomial ℝ}

set_option maxHeartbeats 1500000 in
theorem transport4 (hP : Moments.ends (-1) P) (hQ : Moments.ends (-1) Q) :
    jet (fromPQ P Q 0 0) 4 = fun t =>
      -P.eval t^3 + 3*P.eval t*Q.eval t - S1 P Q t := by
  apply realize_jet (j := 2)
  · simp [hP.1,hQ.1,S1]
  intro t
  have hp := P.hasDerivAt t
  have hq := Q.hasDerivAt t
  have d1 := dS1 P Q t
  convert (((hp.fun_pow 3).neg)
    |>.fun_add ((hp.fun_mul hq).const_mul (3))
    |>.fun_add (d1.neg)) using 1
  · funext s; simp only [Pi.neg_apply]; ring
  rw [force,show (2:ℕ)+1 = 3 from rfl,jetTwo hP Q,jetThree hP hQ]
  simp only [fromPQ,eval_add,eval_C,add_zero,mul_zero]
  ring

theorem end4 (hP : Moments.ends (-1) P) (hQ : Moments.ends (-1) Q) :
    jet (fromPQ P Q 0 0) 4 1 = -S1 P Q 1 := by
  simp [transport4 hP hQ,hP.2,hQ.2]

end
end SmalePugh.Proof.Cub
end

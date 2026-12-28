module

public import SmalePugh.Proof.Transport6
import Mathlib.Tactic.Linarith

/-!
# The inverse transport coefficient of order 7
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
theorem transport7 (hP : Moments.ends (-1) P) (hQ : Moments.ends (-1) Q) :
    jet (fromPQ P Q 0 0) 7 = fun t =>
      P.eval t^6 - 15*P.eval t^4*Q.eval t + 20*P.eval t^3*S1 P Q t + 45/2*P.eval t^2*Q.eval t^2 - 15*P.eval t^2*S2 P Q t - 24*P.eval t*Q.eval t*S1 P Q t + 6*P.eval t*S3 P Q t - 5/2*Q.eval t^3 + 5*Q.eval t*S2 P Q t + 2*S1 P Q t^2 - S4 P Q t := by
  apply realize_jet (j := 5)
  · simp [hP.1,hQ.1,S1,S2,S3,S4]
  intro t
  have hp := P.hasDerivAt t
  have hq := Q.hasDerivAt t
  have d1 := dS1 P Q t
  have d2 := dS2 P Q t
  have d3 := dS3 P Q t
  have d4 := dS4 P Q t
  convert ((hp.fun_pow 6)
    |>.fun_add (((hp.fun_pow 4).fun_mul hq).const_mul (-15))
    |>.fun_add (((hp.fun_pow 3).fun_mul d1).const_mul (20))
    |>.fun_add (((hp.fun_pow 2).fun_mul (hq.fun_pow 2)).const_mul (45/2))
    |>.fun_add (((hp.fun_pow 2).fun_mul d2).const_mul (-15))
    |>.fun_add (((hp.fun_mul hq).fun_mul d1).const_mul (-24))
    |>.fun_add ((hp.fun_mul d3).const_mul (6))
    |>.fun_add ((hq.fun_pow 3).const_mul (-5/2))
    |>.fun_add ((hq.fun_mul d2).const_mul (5))
    |>.fun_add ((d1.fun_pow 2).const_mul (2))
    |>.fun_add (d4.neg)) using 1
  · funext s; simp only [Pi.neg_apply]; ring
  rw [force,show (5:ℕ)+1 = 6 from rfl,transport5 hP hQ,transport6 hP hQ]
  simp only [fromPQ,eval_add,eval_C,add_zero]
  ring

theorem end7 (hP : Moments.ends (-1) P) (hQ : Moments.ends (-1) Q) :
    jet (fromPQ P Q 0 0) 7 1 = 2*S1 P Q 1^2 - S4 P Q 1 := by
  simp [transport7 hP hQ,hP.2,hQ.2]

end
end SmalePugh.Proof.Cub
end

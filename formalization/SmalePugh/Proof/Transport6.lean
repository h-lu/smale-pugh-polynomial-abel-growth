module

public import SmalePugh.Proof.Transport5
import Mathlib.Tactic.Linarith

/-!
# The inverse transport coefficient of order 6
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
theorem transport6 (hP : Moments.ends (-1) P) (hQ : Moments.ends (-1) Q) :
    jet (fromPQ P Q 0 0) 6 = fun t =>
      -P.eval t^5 + 10*P.eval t^3*Q.eval t - 10*P.eval t^2*S1 P Q t - 15/2*P.eval t*Q.eval t^2 + 5*P.eval t*S2 P Q t + 4*Q.eval t*S1 P Q t - S3 P Q t := by
  apply realize_jet (j := 4)
  · simp [hP.1,hQ.1,S1,S2,S3]
  intro t
  have hp := P.hasDerivAt t
  have hq := Q.hasDerivAt t
  have d1 := dS1 P Q t
  have d2 := dS2 P Q t
  have d3 := dS3 P Q t
  convert (((hp.fun_pow 5).neg)
    |>.fun_add (((hp.fun_pow 3).fun_mul hq).const_mul (10))
    |>.fun_add (((hp.fun_pow 2).fun_mul d1).const_mul (-10))
    |>.fun_add ((hp.fun_mul (hq.fun_pow 2)).const_mul (-15/2))
    |>.fun_add ((hp.fun_mul d2).const_mul (5))
    |>.fun_add ((hq.fun_mul d1).const_mul (4))
    |>.fun_add (d3.neg)) using 1
  · funext s; simp only [Pi.neg_apply]; ring
  rw [force,show (4:ℕ)+1 = 5 from rfl,transport4 hP hQ,transport5 hP hQ]
  simp only [fromPQ,eval_add,eval_C,add_zero]
  ring

theorem end6 (hP : Moments.ends (-1) P) (hQ : Moments.ends (-1) Q) :
    jet (fromPQ P Q 0 0) 6 1 = -S3 P Q 1 := by
  simp [transport6 hP hQ,hP.2,hQ.2]

end
end SmalePugh.Proof.Cub
end

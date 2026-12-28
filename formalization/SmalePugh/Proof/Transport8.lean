module

public import SmalePugh.Proof.Transport7
import Mathlib.Tactic.Linarith

/-!
# The inverse transport coefficient of order 8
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
theorem transport8 (hP : Moments.ends (-1) P) (hQ : Moments.ends (-1) Q) :
    jet (fromPQ P Q 0 0) 8 = fun t =>
      -P.eval t^7 + 21*P.eval t^5*Q.eval t - 35*P.eval t^4*S1 P Q t - 105/2*P.eval t^3*Q.eval t^2 + 35*P.eval t^3*S2 P Q t + 84*P.eval t^2*Q.eval t*S1 P Q t - 21*P.eval t^2*S3 P Q t + 35/2*P.eval t*Q.eval t^3 - 35*P.eval t*Q.eval t*S2 P Q t - 14*P.eval t*S1 P Q t^2 + 7*P.eval t*S4 P Q t - 12*Q.eval t^2*S1 P Q t + 6*Q.eval t*S3 P Q t + 5*S1 P Q t*S2 P Q t - S5 P Q t := by
  apply realize_jet (j := 6)
  · simp [hP.1,hQ.1,S1,S2,S3,S4,S5]
  intro t
  have hp := P.hasDerivAt t
  have hq := Q.hasDerivAt t
  have d1 := dS1 P Q t
  have d2 := dS2 P Q t
  have d3 := dS3 P Q t
  have d4 := dS4 P Q t
  have d5 := dS5 P Q t
  convert (((hp.fun_pow 7).neg)
    |>.fun_add (((hp.fun_pow 5).fun_mul hq).const_mul (21))
    |>.fun_add (((hp.fun_pow 4).fun_mul d1).const_mul (-35))
    |>.fun_add (((hp.fun_pow 3).fun_mul (hq.fun_pow 2)).const_mul (-105/2))
    |>.fun_add (((hp.fun_pow 3).fun_mul d2).const_mul (35))
    |>.fun_add ((((hp.fun_pow 2).fun_mul hq).fun_mul d1).const_mul (84))
    |>.fun_add (((hp.fun_pow 2).fun_mul d3).const_mul (-21))
    |>.fun_add ((hp.fun_mul (hq.fun_pow 3)).const_mul (35/2))
    |>.fun_add (((hp.fun_mul hq).fun_mul d2).const_mul (-35))
    |>.fun_add ((hp.fun_mul (d1.fun_pow 2)).const_mul (-14))
    |>.fun_add ((hp.fun_mul d4).const_mul (7))
    |>.fun_add (((hq.fun_pow 2).fun_mul d1).const_mul (-12))
    |>.fun_add ((hq.fun_mul d3).const_mul (6))
    |>.fun_add ((d1.fun_mul d2).const_mul (5))
    |>.fun_add (d5.neg)) using 1
  · funext s; simp only [Pi.neg_apply]; ring
  rw [force,show (6:ℕ)+1 = 7 from rfl,transport6 hP hQ,transport7 hP hQ]
  simp only [fromPQ,eval_add,eval_C,add_zero]
  ring

theorem end8 (hP : Moments.ends (-1) P) (hQ : Moments.ends (-1) Q) :
    jet (fromPQ P Q 0 0) 8 1 = 5*S1 P Q 1*S2 P Q 1 - S5 P Q 1 := by
  simp [transport8 hP hQ,hP.2,hQ.2]

end
end SmalePugh.Proof.Cub
end

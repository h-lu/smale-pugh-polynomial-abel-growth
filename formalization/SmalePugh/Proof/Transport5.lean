module

public import SmalePugh.Proof.Transport4
import Mathlib.Tactic.Linarith

/-!
# The inverse transport coefficient of order 5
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
theorem transport5 (hP : Moments.ends (-1) P) (hQ : Moments.ends (-1) Q) :
    jet (fromPQ P Q 0 0) 5 = fun t =>
      P.eval t^4 - 6*P.eval t^2*Q.eval t + 4*P.eval t*S1 P Q t + 3/2*Q.eval t^2 - S2 P Q t := by
  apply realize_jet (j := 3)
  · simp [hP.1,hQ.1,S1,S2]
  intro t
  have hp := P.hasDerivAt t
  have hq := Q.hasDerivAt t
  have d1 := dS1 P Q t
  have d2 := dS2 P Q t
  convert ((hp.fun_pow 4)
    |>.fun_add (((hp.fun_pow 2).fun_mul hq).const_mul (-6))
    |>.fun_add ((hp.fun_mul d1).const_mul (4))
    |>.fun_add ((hq.fun_pow 2).const_mul (3/2))
    |>.fun_add (d2.neg)) using 1
  · funext s; simp only [Pi.neg_apply]; ring
  rw [force,show (3:ℕ)+1 = 4 from rfl,jetThree hP hQ,transport4 hP hQ]
  simp only [fromPQ,eval_add,eval_C,add_zero,mul_zero]
  ring

theorem end5 (hP : Moments.ends (-1) P) (hQ : Moments.ends (-1) Q) :
    jet (fromPQ P Q 0 0) 5 1 = -S2 P Q 1 := by
  simp [transport5 hP hQ,hP.2,hQ.2]

end
end SmalePugh.Proof.Cub
end

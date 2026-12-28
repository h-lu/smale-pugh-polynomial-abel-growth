module

public import SmalePugh.Proof.JetMoments
import Mathlib.Tactic.Linarith

/-!
# The partial moment used in the eighth transport coefficient
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Cub
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Polynomial

def accL (q w : ℝ) := accum (fun t => L.derivative.eval t * (primitive q w 0).eval t)

theorem accL_formula (q w r : ℝ) : accL q w r =
    4*q*r^7/7 - 8*q*r^5/7 + 4*q*r^3/7 - 77*r^8*w/8 + 103*r^6*w/6 - 23*r^4*w/4 - 3*r^2*w/2 - 7*w/24 := by
  let T := fun t : ℝ =>
      (-77*w / 8)*t^8 +
      (4*q / 7)*t^7 +
      (103*w / 6)*t^6 +
      (-8*q / 7)*t^5 +
      (-23*w / 4)*t^4 +
      (4*q / 7)*t^3 +
      (-3*w / 2)*t^2
  let F := fun t : ℝ => L.derivative.eval t * (primitive q w 0).eval t
  have hd (t : ℝ) : HasDerivAt T (F t) t := by
    have ht := hasDerivAt_id' t
    refine (((ht.fun_pow 8).const_mul (-77*w / 8))
      |>.fun_add ((ht.fun_pow 7).const_mul (4*q / 7))
      |>.fun_add ((ht.fun_pow 6).const_mul (103*w / 6))
      |>.fun_add ((ht.fun_pow 5).const_mul (-8*q / 7))
      |>.fun_add ((ht.fun_pow 4).const_mul (-23*w / 4))
      |>.fun_add ((ht.fun_pow 3).const_mul (4*q / 7))
      |>.fun_add ((ht.fun_pow 2).const_mul (-3*w / 2))).congr_deriv ?_
    simp only [F,primitive,eval_add,eval_mul,eval_C,
      deriv_L,eval_M,eval_V,eval_L]
    ring
  have hc : Continuous F := by unfold F; fun_prop
  change accum F r = _
  rw [accum_eq hc hd]
  unfold T
  ring

end
end SmalePugh.Proof.Cub
end

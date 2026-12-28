module

public import SmalePugh.Proof.JetMoments
import Mathlib.Tactic.Linarith

/-!
# Signed area of two cubic primitives
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Cub
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Polynomial

set_option maxHeartbeats 1000000 in
theorem area_primitive (q w h u a b : ℝ) :
    S1 (primitive q w h) (primitive u a b) 1 = -8*(a*q-u*w)/15 := by
  let T := fun t : ℝ =>
      ((77*a - 4*b)*(-4*h + 77*w) / 32)*t^8 +
      (-(308*a*q - 16*b*q - 12*h*u + 231*u*w) / 28)*t^7 +
      ((2828*a*h - 56595*a*w - 144*b*h + 2884*b*w + 84*q*u) / 168)*t^6 +
      ((3136*a*q - 160*b*q - 100*h*u + 2009*u*w) / 140)*t^5 +
      (-(3724*a*h - 93639*a*w - 176*b*h + 4508*b*w + 784*q*u) / 784)*t^4 +
      (-(980*a*q - 48*b*q - 12*h*u + 343*u*w) / 84)*t^3 +
      ((-980*a*h + 12005*a*w + 48*b*h - 588*b*w + 196*q*u) / 392)*t^2 +
      (-u*(-4*h + 49*w) / 28)*t^1
  let F := fun t : ℝ => (primitive u a b).derivative.eval t * (primitive q w h).eval t
  have hd (t : ℝ) : HasDerivAt T (F t) t := by
    have ht := hasDerivAt_id' t
    refine (((ht.fun_pow 8).const_mul ((77*a - 4*b)*(-4*h + 77*w) / 32))
      |>.fun_add ((ht.fun_pow 7).const_mul (-(308*a*q - 16*b*q - 12*h*u + 231*u*w) / 28))
      |>.fun_add ((ht.fun_pow 6).const_mul ((2828*a*h - 56595*a*w - 144*b*h + 2884*b*w + 84*q*u) / 168))
      |>.fun_add ((ht.fun_pow 5).const_mul ((3136*a*q - 160*b*q - 100*h*u + 2009*u*w) / 140))
      |>.fun_add ((ht.fun_pow 4).const_mul (-(3724*a*h - 93639*a*w - 176*b*h + 4508*b*w + 784*q*u) / 784))
      |>.fun_add ((ht.fun_pow 3).const_mul (-(980*a*q - 48*b*q - 12*h*u + 343*u*w) / 84))
      |>.fun_add ((ht.fun_pow 2).const_mul ((-980*a*h + 12005*a*w + 48*b*h - 588*b*w + 196*q*u) / 392))
      |>.fun_add ((ht.fun_pow 1).const_mul (-u*(-4*h + 49*w) / 28))).congr_deriv ?_
    simp only [F,primitive,derivative_add,derivative_C_mul,eval_add,eval_mul,eval_C,
      deriv_M,deriv_V,deriv_L,eval_M,eval_V,eval_L]
    ring
  have hc : Continuous F := by unfold F; fun_prop
  change accum F 1 = _
  rw [accum_eq hc hd]
  unfold T
  ring

end
end SmalePugh.Proof.Cub
end

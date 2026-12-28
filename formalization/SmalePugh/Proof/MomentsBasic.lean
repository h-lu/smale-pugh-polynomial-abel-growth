module

public import SmalePugh.Proof.JetMoments
import Mathlib.Tactic.Linarith

/-!
# Polynomial moments of the quartic primitives
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Cub
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Polynomial

set_option maxHeartbeats 2000000 in
theorem moment_m1 (q w h : ℝ) :
    m 1 q w h = 0 := by
  let T := fun t : ℝ =>
      (-(-4*h + 77*w) / 8)*t^8 +
      (4*q / 7)*t^7 +
      ((-36*h + 721*w) / 42)*t^6 +
      (-8*q / 7)*t^5 +
      (-(-44*h + 1127*w) / 196)*t^4 +
      (4*q / 7)*t^3 +
      (-3*(-4*h + 49*w) / 98)*t^2
  let F := fun t : ℝ => L.derivative.eval t * (primitive q w h).eval t^1
  have hd (t : ℝ) : HasDerivAt T (F t) t := by
    have ht := hasDerivAt_id' t
    refine (((ht.fun_pow 8).const_mul (-(-4*h + 77*w) / 8))
      |>.fun_add ((ht.fun_pow 7).const_mul (4*q / 7))
      |>.fun_add ((ht.fun_pow 6).const_mul ((-36*h + 721*w) / 42))
      |>.fun_add ((ht.fun_pow 5).const_mul (-8*q / 7))
      |>.fun_add ((ht.fun_pow 4).const_mul (-(-44*h + 1127*w) / 196))
      |>.fun_add ((ht.fun_pow 3).const_mul (4*q / 7))
      |>.fun_add ((ht.fun_pow 2).const_mul (-3*(-4*h + 49*w) / 98))).congr_deriv ?_
    simp only [F,primitive,eval_add,eval_mul,eval_C,
      deriv_L,eval_M,eval_V,eval_L]
    ring
  have hc : Continuous F := by unfold F; fun_prop
  change accum F 1 = _
  rw [accum_eq hc hd]
  unfold T
  ring

set_option maxHeartbeats 2000000 in
theorem moment_m2 (q w h : ℝ) :
    m 2 q w h = 1024*h*q/169785 := by
  let T := fun t : ℝ =>
      (-(-4*h + 77*w)^2 / 48)*t^12 +
      (2*q*(-4*h + 77*w) / 11)*t^11 +
      (-(-240*h^2 + 9464*h*w + 112*q^2 - 93247*w^2) / 280)*t^10 +
      (-8*q*(-16*h + 315*w) / 63)*t^9 +
      ((-464*h^2 + 19656*h*w + 952*q^2 - 206829*w^2) / 784)*t^8 +
      (4*q*(-148*h + 3087*w) / 343)*t^7 +
      (-(144*h^2 + 2744*h*w + 5096*q^2 - 112847*w^2) / 4116)*t^6 +
      (-8*q*(-8*h + 245*w) / 245)*t^5 +
      ((464*h^2 - 16072*h*w + 2352*q^2 + 127253*w^2) / 5488)*t^4 +
      (-2*q*(-4*h + 49*w) / 49)*t^3 +
      (3*(-4*h + 49*w)^2 / 2744)*t^2
  let F := fun t : ℝ => L.derivative.eval t * (primitive q w h).eval t^2
  have hd (t : ℝ) : HasDerivAt T (F t) t := by
    have ht := hasDerivAt_id' t
    refine (((ht.fun_pow 12).const_mul (-(-4*h + 77*w)^2 / 48))
      |>.fun_add ((ht.fun_pow 11).const_mul (2*q*(-4*h + 77*w) / 11))
      |>.fun_add ((ht.fun_pow 10).const_mul (-(-240*h^2 + 9464*h*w + 112*q^2 - 93247*w^2) / 280))
      |>.fun_add ((ht.fun_pow 9).const_mul (-8*q*(-16*h + 315*w) / 63))
      |>.fun_add ((ht.fun_pow 8).const_mul ((-464*h^2 + 19656*h*w + 952*q^2 - 206829*w^2) / 784))
      |>.fun_add ((ht.fun_pow 7).const_mul (4*q*(-148*h + 3087*w) / 343))
      |>.fun_add ((ht.fun_pow 6).const_mul (-(144*h^2 + 2744*h*w + 5096*q^2 - 112847*w^2) / 4116))
      |>.fun_add ((ht.fun_pow 5).const_mul (-8*q*(-8*h + 245*w) / 245))
      |>.fun_add ((ht.fun_pow 4).const_mul ((464*h^2 - 16072*h*w + 2352*q^2 + 127253*w^2) / 5488))
      |>.fun_add ((ht.fun_pow 3).const_mul (-2*q*(-4*h + 49*w) / 49))
      |>.fun_add ((ht.fun_pow 2).const_mul (3*(-4*h + 49*w)^2 / 2744))).congr_deriv ?_
    simp only [F,primitive,eval_add,eval_mul,eval_C,
      deriv_L,eval_M,eval_V,eval_L]
    ring
  have hc : Continuous F := by unfold F; fun_prop
  change accum F 1 = _
  rw [accum_eq hc hd]
  unfold T
  ring

set_option maxHeartbeats 2000000 in
theorem moment_m3 (q w h : ℝ) :
    m 3 q w h = 512*q*(32*h^2 - 392*h*w + 49*q^2 - 2401*w^2)/5150145 := by
  let T := fun t : ℝ =>
      (-(-4*h + 77*w)^3 / 256)*t^16 +
      (q*(-4*h + 77*w)^2 / 20)*t^15 +
      (-3*(-4*h + 77*w)*(-16*h^2 + 632*h*w + 16*q^2 - 6237*w^2) / 224)*t^14 +
      (q*(-528*h^2 + 20664*h*w + 56*q^2 - 202125*w^2) / 182)*t^13 +
      ((3008*h^3 - 183568*h^2*w - 10304*h*q^2 + 3726548*h*w^2 + 201488*q^2*w - 25169683*w^3) / 3136)*t^12 +
      (-3*q*(-2608*h^2 + 105560*h*w + 896*q^2 - 1066387*w^2) / 2156)*t^11 +
      (-(14400*h^3 - 1050672*h^2*w - 249984*h*q^2 + 24658956*h*w^2 + 5037984*q^2*w - 188087137*w^3) / 54880)*t^10 +
      (q*(-1552*h^2 + 70168*h*w + 1960*q^2 - 780325*w^2) / 1029)*t^9 +
      (3*(-15296*h^3 + 709520*h^2*w - 257152*h*q^2 - 9728852*h*w^2 + 5608736*q^2*w + 33294667*w^3) / 307328)*t^8 +
      (-q*(2256*h^2 - 31752*h*w + 12544*q^2 - 295323*w^2) / 9604)*t^7 +
      (-(-2880*h^3 + 187376*h^2*w - 15680*h*q^2 - 3755164*h*w^2 + 653072*q^2*w + 23176853*w^3) / 76832)*t^6 +
      (3*q*(208*h^2 - 7448*h*w + 392*q^2 + 60025*w^2) / 3430)*t^5 +
      (-(-4*h + 49*w)*(752*h^2 - 25480*h*w + 7056*q^2 + 199283*w^2) / 153664)*t^4 +
      (3*q*(-4*h + 49*w)^2 / 1372)*t^3 +
      (-3*(-4*h + 49*w)^3 / 76832)*t^2
  let F := fun t : ℝ => L.derivative.eval t * (primitive q w h).eval t^3
  have hd (t : ℝ) : HasDerivAt T (F t) t := by
    have ht := hasDerivAt_id' t
    refine (((ht.fun_pow 16).const_mul (-(-4*h + 77*w)^3 / 256))
      |>.fun_add ((ht.fun_pow 15).const_mul (q*(-4*h + 77*w)^2 / 20))
      |>.fun_add ((ht.fun_pow 14).const_mul (-3*(-4*h + 77*w)*(-16*h^2 + 632*h*w + 16*q^2 - 6237*w^2) / 224))
      |>.fun_add ((ht.fun_pow 13).const_mul (q*(-528*h^2 + 20664*h*w + 56*q^2 - 202125*w^2) / 182))
      |>.fun_add ((ht.fun_pow 12).const_mul ((3008*h^3 - 183568*h^2*w - 10304*h*q^2 + 3726548*h*w^2 + 201488*q^2*w - 25169683*w^3) / 3136))
      |>.fun_add ((ht.fun_pow 11).const_mul (-3*q*(-2608*h^2 + 105560*h*w + 896*q^2 - 1066387*w^2) / 2156))
      |>.fun_add ((ht.fun_pow 10).const_mul (-(14400*h^3 - 1050672*h^2*w - 249984*h*q^2 + 24658956*h*w^2 + 5037984*q^2*w - 188087137*w^3) / 54880))
      |>.fun_add ((ht.fun_pow 9).const_mul (q*(-1552*h^2 + 70168*h*w + 1960*q^2 - 780325*w^2) / 1029))
      |>.fun_add ((ht.fun_pow 8).const_mul (3*(-15296*h^3 + 709520*h^2*w - 257152*h*q^2 - 9728852*h*w^2 + 5608736*q^2*w + 33294667*w^3) / 307328))
      |>.fun_add ((ht.fun_pow 7).const_mul (-q*(2256*h^2 - 31752*h*w + 12544*q^2 - 295323*w^2) / 9604))
      |>.fun_add ((ht.fun_pow 6).const_mul (-(-2880*h^3 + 187376*h^2*w - 15680*h*q^2 - 3755164*h*w^2 + 653072*q^2*w + 23176853*w^3) / 76832))
      |>.fun_add ((ht.fun_pow 5).const_mul (3*q*(208*h^2 - 7448*h*w + 392*q^2 + 60025*w^2) / 3430))
      |>.fun_add ((ht.fun_pow 4).const_mul (-(-4*h + 49*w)*(752*h^2 - 25480*h*w + 7056*q^2 + 199283*w^2) / 153664))
      |>.fun_add ((ht.fun_pow 3).const_mul (3*q*(-4*h + 49*w)^2 / 1372))
      |>.fun_add ((ht.fun_pow 2).const_mul (-3*(-4*h + 49*w)^3 / 76832))).congr_deriv ?_
    simp only [F,primitive,eval_add,eval_mul,eval_C,
      deriv_L,eval_M,eval_V,eval_L]
    ring
  have hc : Continuous F := by unfold F; fun_prop
  change accum F 1 = _
  rw [accum_eq hc hd]
  unfold T
  ring

end
end SmalePugh.Proof.Cub
end

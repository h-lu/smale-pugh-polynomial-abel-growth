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
theorem moment_c1 (q w : ℝ) :
    intL (fun t => (primitive q w 0).eval t * L.eval t) = 512*q/169785 := by
  let T := fun t : ℝ =>
      (77*w / 12)*t^12 +
      (-4*q / 11)*t^11 +
      (-169*w / 10)*t^10 +
      (64*q / 63)*t^9 +
      (351*w / 28)*t^8 +
      (-296*q / 343)*t^7 +
      (-w / 3)*t^6 +
      (32*q / 245)*t^5 +
      (-41*w / 28)*t^4 +
      (4*q / 49)*t^3 +
      (-3*w / 14)*t^2
  let F := fun t : ℝ => L.derivative.eval t * ((primitive q w 0).eval t * L.eval t)
  have hd (t : ℝ) : HasDerivAt T (F t) t := by
    have ht := hasDerivAt_id' t
    refine (((ht.fun_pow 12).const_mul (77*w / 12))
      |>.fun_add ((ht.fun_pow 11).const_mul (-4*q / 11))
      |>.fun_add ((ht.fun_pow 10).const_mul (-169*w / 10))
      |>.fun_add ((ht.fun_pow 9).const_mul (64*q / 63))
      |>.fun_add ((ht.fun_pow 8).const_mul (351*w / 28))
      |>.fun_add ((ht.fun_pow 7).const_mul (-296*q / 343))
      |>.fun_add ((ht.fun_pow 6).const_mul (-w / 3))
      |>.fun_add ((ht.fun_pow 5).const_mul (32*q / 245))
      |>.fun_add ((ht.fun_pow 4).const_mul (-41*w / 28))
      |>.fun_add ((ht.fun_pow 3).const_mul (4*q / 49))
      |>.fun_add ((ht.fun_pow 2).const_mul (-3*w / 14))).congr_deriv ?_
    simp only [F,primitive,eval_add,eval_mul,eval_C,
      deriv_L,eval_M,eval_V,eval_L]
    ring
  have hc : Continuous F := by unfold F; fun_prop
  change accum F 1 = _
  rw [accum_eq hc hd]
  unfold T
  ring

set_option maxHeartbeats 2000000 in
theorem moment_c2 (q w : ℝ) :
    intL (fun t => (primitive q w 0).eval t^2 * L.eval t) = -4096*q*w/315315 := by
  let T := fun t : ℝ =>
      (5929*w^2 / 64)*t^16 +
      (-154*q*w / 15)*t^15 +
      ((16*q^2 - 18403*w^2) / 56)*t^14 +
      (492*q*w / 13)*t^13 +
      (-(368*q^2 - 133091*w^2) / 336)*t^12 +
      (-3770*q*w / 77)*t^11 +
      (3*(992*q^2 - 97853*w^2) / 1960)*t^10 +
      (1432*q*w / 63)*t^9 +
      (-(1312*q^2 + 49637*w^2) / 1568)*t^8 +
      (54*q*w / 49)*t^7 +
      ((80*q^2 + 19159*w^2) / 1176)*t^6 +
      (-76*q*w / 35)*t^5 +
      ((48*q^2 + 3479*w^2) / 784)*t^4 +
      (-2*q*w / 7)*t^3 +
      (3*w^2 / 8)*t^2
  let F := fun t : ℝ => L.derivative.eval t * ((primitive q w 0).eval t^2 * L.eval t)
  have hd (t : ℝ) : HasDerivAt T (F t) t := by
    have ht := hasDerivAt_id' t
    refine (((ht.fun_pow 16).const_mul (5929*w^2 / 64))
      |>.fun_add ((ht.fun_pow 15).const_mul (-154*q*w / 15))
      |>.fun_add ((ht.fun_pow 14).const_mul ((16*q^2 - 18403*w^2) / 56))
      |>.fun_add ((ht.fun_pow 13).const_mul (492*q*w / 13))
      |>.fun_add ((ht.fun_pow 12).const_mul (-(368*q^2 - 133091*w^2) / 336))
      |>.fun_add ((ht.fun_pow 11).const_mul (-3770*q*w / 77))
      |>.fun_add ((ht.fun_pow 10).const_mul (3*(992*q^2 - 97853*w^2) / 1960))
      |>.fun_add ((ht.fun_pow 9).const_mul (1432*q*w / 63))
      |>.fun_add ((ht.fun_pow 8).const_mul (-(1312*q^2 + 49637*w^2) / 1568))
      |>.fun_add ((ht.fun_pow 7).const_mul (54*q*w / 49))
      |>.fun_add ((ht.fun_pow 6).const_mul ((80*q^2 + 19159*w^2) / 1176))
      |>.fun_add ((ht.fun_pow 5).const_mul (-76*q*w / 35))
      |>.fun_add ((ht.fun_pow 4).const_mul ((48*q^2 + 3479*w^2) / 784))
      |>.fun_add ((ht.fun_pow 3).const_mul (-2*q*w / 7))
      |>.fun_add ((ht.fun_pow 2).const_mul (3*w^2 / 8))).congr_deriv ?_
    simp only [F,primitive,eval_add,eval_mul,eval_C,
      deriv_L,eval_M,eval_V,eval_L]
    ring
  have hc : Continuous F := by unfold F; fun_prop
  change accum F 1 = _
  rw [accum_eq hc hd]
  unfold T
  ring

set_option maxHeartbeats 2000000 in
theorem moment_c3 (q w : ℝ) :
    intL (fun t => (primitive q w 0).eval t^3 * L.eval t) = 4096*q*(76*q^2 - 441*w^2)/237642405 := by
  let T := fun t : ℝ =>
      (456533*w^3 / 320)*t^20 +
      (-17787*q*w^2 / 76)*t^19 +
      (77*w*(16*q^2 - 7931*w^2) / 96)*t^18 +
      (-q*(4*q^2 - 18249*w^2) / 17)*t^17 +
      (-w*(3876*q^2 - 677677*w^2) / 64)*t^16 +
      (2*q*(20*q^2 - 32739*w^2) / 35)*t^15 +
      (w*(43284*q^2 - 2910943*w^2) / 392)*t^14 +
      (-q*(1388*q^2 - 918897*w^2) / 637)*t^13 +
      (-9*w*(2312*q^2 - 26999*w^2) / 224)*t^12 +
      (q*(2144*q^2 - 365883*w^2) / 1078)*t^11 +
      (w*(16536*q^2 + 500339*w^2) / 560)*t^10 +
      (-q*(116*q^2 + 17199*w^2) / 147)*t^9 +
      (w*(780*q^2 - 25921*w^2) / 224)*t^8 +
      (8*q*(q^2 + 1470*w^2) / 343)*t^7 +
      (-w*(20*q^2 + 623*w^2) / 8)*t^6 +
      (3*q*(4*q^2 + 833*w^2) / 245)*t^5 +
      (-w*(144*q^2 + 4949*w^2) / 448)*t^4 +
      (3*q*w^2 / 4)*t^3 +
      (-21*w^3 / 32)*t^2
  let F := fun t : ℝ => L.derivative.eval t * ((primitive q w 0).eval t^3 * L.eval t)
  have hd (t : ℝ) : HasDerivAt T (F t) t := by
    have ht := hasDerivAt_id' t
    refine (((ht.fun_pow 20).const_mul (456533*w^3 / 320))
      |>.fun_add ((ht.fun_pow 19).const_mul (-17787*q*w^2 / 76))
      |>.fun_add ((ht.fun_pow 18).const_mul (77*w*(16*q^2 - 7931*w^2) / 96))
      |>.fun_add ((ht.fun_pow 17).const_mul (-q*(4*q^2 - 18249*w^2) / 17))
      |>.fun_add ((ht.fun_pow 16).const_mul (-w*(3876*q^2 - 677677*w^2) / 64))
      |>.fun_add ((ht.fun_pow 15).const_mul (2*q*(20*q^2 - 32739*w^2) / 35))
      |>.fun_add ((ht.fun_pow 14).const_mul (w*(43284*q^2 - 2910943*w^2) / 392))
      |>.fun_add ((ht.fun_pow 13).const_mul (-q*(1388*q^2 - 918897*w^2) / 637))
      |>.fun_add ((ht.fun_pow 12).const_mul (-9*w*(2312*q^2 - 26999*w^2) / 224))
      |>.fun_add ((ht.fun_pow 11).const_mul (q*(2144*q^2 - 365883*w^2) / 1078))
      |>.fun_add ((ht.fun_pow 10).const_mul (w*(16536*q^2 + 500339*w^2) / 560))
      |>.fun_add ((ht.fun_pow 9).const_mul (-q*(116*q^2 + 17199*w^2) / 147))
      |>.fun_add ((ht.fun_pow 8).const_mul (w*(780*q^2 - 25921*w^2) / 224))
      |>.fun_add ((ht.fun_pow 7).const_mul (8*q*(q^2 + 1470*w^2) / 343))
      |>.fun_add ((ht.fun_pow 6).const_mul (-w*(20*q^2 + 623*w^2) / 8))
      |>.fun_add ((ht.fun_pow 5).const_mul (3*q*(4*q^2 + 833*w^2) / 245))
      |>.fun_add ((ht.fun_pow 4).const_mul (-w*(144*q^2 + 4949*w^2) / 448))
      |>.fun_add ((ht.fun_pow 3).const_mul (3*q*w^2 / 4))
      |>.fun_add ((ht.fun_pow 2).const_mul (-21*w^3 / 32))).congr_deriv ?_
    simp only [F,primitive,eval_add,eval_mul,eval_C,
      deriv_L,eval_M,eval_V,eval_L]
    ring
  have hc : Continuous F := by unfold F; fun_prop
  change accum F 1 = _
  rw [accum_eq hc hd]
  unfold T
  ring

set_option maxHeartbeats 2000000 in
theorem moment_d1 (q w : ℝ) :
    intL (fun t => (primitive q w 0).eval t * L.eval t^2) = 16384*q/15450435 := by
  let T := fun t : ℝ =>
      (-77*w / 16)*t^16 +
      (4*q / 15)*t^15 +
      (235*w / 14)*t^14 +
      (-88*q / 91)*t^13 +
      (-1639*w / 84)*t^12 +
      (652*q / 539)*t^11 +
      (3127*w / 490)*t^10 +
      (-1552*q / 3087)*t^9 +
      (905*w / 392)*t^8 +
      (-188*q / 2401)*t^7 +
      (-239*w / 294)*t^6 +
      (104*q / 1715)*t^5 +
      (-59*w / 196)*t^4 +
      (4*q / 343)*t^3 +
      (-3*w / 98)*t^2
  let F := fun t : ℝ => L.derivative.eval t * ((primitive q w 0).eval t * L.eval t^2)
  have hd (t : ℝ) : HasDerivAt T (F t) t := by
    have ht := hasDerivAt_id' t
    refine (((ht.fun_pow 16).const_mul (-77*w / 16))
      |>.fun_add ((ht.fun_pow 15).const_mul (4*q / 15))
      |>.fun_add ((ht.fun_pow 14).const_mul (235*w / 14))
      |>.fun_add ((ht.fun_pow 13).const_mul (-88*q / 91))
      |>.fun_add ((ht.fun_pow 12).const_mul (-1639*w / 84))
      |>.fun_add ((ht.fun_pow 11).const_mul (652*q / 539))
      |>.fun_add ((ht.fun_pow 10).const_mul (3127*w / 490))
      |>.fun_add ((ht.fun_pow 9).const_mul (-1552*q / 3087))
      |>.fun_add ((ht.fun_pow 8).const_mul (905*w / 392))
      |>.fun_add ((ht.fun_pow 7).const_mul (-188*q / 2401))
      |>.fun_add ((ht.fun_pow 6).const_mul (-239*w / 294))
      |>.fun_add ((ht.fun_pow 5).const_mul (104*q / 1715))
      |>.fun_add ((ht.fun_pow 4).const_mul (-59*w / 196))
      |>.fun_add ((ht.fun_pow 3).const_mul (4*q / 343))
      |>.fun_add ((ht.fun_pow 2).const_mul (-3*w / 98))).congr_deriv ?_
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

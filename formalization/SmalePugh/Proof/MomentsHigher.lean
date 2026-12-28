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
theorem moment_r4 (q w : ℝ) :
    intL (fun t => (primitive q w 0).eval t^4) = -8192*q*w*(19*q^2 - 819*w^2)/2078505 := by
  let T := fun t : ℝ =>
      (-35153041*w^4 / 1280)*t^20 +
      (456533*q*w^3 / 76)*t^19 +
      (-5929*w^2*(96*q^2 - 24101*w^2) / 1152)*t^18 +
      (308*q*w*(q^2 - 1540*w^2) / 17)*t^17 +
      (-(64*q^4 - 604296*q^2*w^2 + 54078409*w^4) / 256)*t^16 +
      (-q*w*(1336*q^2 - 745437*w^2) / 15)*t^15 +
      ((1984*q^4 - 6890184*q^2*w^2 + 245014847*w^4) / 1568)*t^14 +
      (4*q*w*(563*q^2 - 130585*w^2) / 13)*t^13 +
      (-(6912*q^4 - 10369968*q^2*w^2 + 85381961*w^4) / 2688)*t^12 +
      (-q*w*(3616*q^2 - 253379*w^2) / 22)*t^11 +
      ((5888*q^4 - 3154032*q^2*w^2 - 31431491*w^4) / 2240)*t^10 +
      (4*q*w*(163*q^2 + 4410*w^2) / 9)*t^9 +
      (-(1216*q^4 + 10584*q^2*w^2 - 2489837*w^4) / 896)*t^8 +
      (-q*w*(8*q^2 + 889*w^2))*t^7 +
      ((192*q^4 + 55272*q^2*w^2 + 833147*w^4) / 672)*t^6 +
      (-4*q*w*(3*q^2 + 245*w^2) / 5)*t^5 +
      (7*w^2*(288*q^2 + 5537*w^2) / 256)*t^4 +
      (-49*q*w^3 / 4)*t^3 +
      (1029*w^4 / 128)*t^2
  let F := fun t : ℝ => L.derivative.eval t * (primitive q w 0).eval t^4
  have hd (t : ℝ) : HasDerivAt T (F t) t := by
    have ht := hasDerivAt_id' t
    refine (((ht.fun_pow 20).const_mul (-35153041*w^4 / 1280))
      |>.fun_add ((ht.fun_pow 19).const_mul (456533*q*w^3 / 76))
      |>.fun_add ((ht.fun_pow 18).const_mul (-5929*w^2*(96*q^2 - 24101*w^2) / 1152))
      |>.fun_add ((ht.fun_pow 17).const_mul (308*q*w*(q^2 - 1540*w^2) / 17))
      |>.fun_add ((ht.fun_pow 16).const_mul (-(64*q^4 - 604296*q^2*w^2 + 54078409*w^4) / 256))
      |>.fun_add ((ht.fun_pow 15).const_mul (-q*w*(1336*q^2 - 745437*w^2) / 15))
      |>.fun_add ((ht.fun_pow 14).const_mul ((1984*q^4 - 6890184*q^2*w^2 + 245014847*w^4) / 1568))
      |>.fun_add ((ht.fun_pow 13).const_mul (4*q*w*(563*q^2 - 130585*w^2) / 13))
      |>.fun_add ((ht.fun_pow 12).const_mul (-(6912*q^4 - 10369968*q^2*w^2 + 85381961*w^4) / 2688))
      |>.fun_add ((ht.fun_pow 11).const_mul (-q*w*(3616*q^2 - 253379*w^2) / 22))
      |>.fun_add ((ht.fun_pow 10).const_mul ((5888*q^4 - 3154032*q^2*w^2 - 31431491*w^4) / 2240))
      |>.fun_add ((ht.fun_pow 9).const_mul (4*q*w*(163*q^2 + 4410*w^2) / 9))
      |>.fun_add ((ht.fun_pow 8).const_mul (-(1216*q^4 + 10584*q^2*w^2 - 2489837*w^4) / 896))
      |>.fun_add ((ht.fun_pow 7).const_mul (-q*w*(8*q^2 + 889*w^2)))
      |>.fun_add ((ht.fun_pow 6).const_mul ((192*q^4 + 55272*q^2*w^2 + 833147*w^4) / 672))
      |>.fun_add ((ht.fun_pow 5).const_mul (-4*q*w*(3*q^2 + 245*w^2) / 5))
      |>.fun_add ((ht.fun_pow 4).const_mul (7*w^2*(288*q^2 + 5537*w^2) / 256))
      |>.fun_add ((ht.fun_pow 3).const_mul (-49*q*w^3 / 4))
      |>.fun_add ((ht.fun_pow 2).const_mul (1029*w^4 / 128))).congr_deriv ?_
    simp only [F,primitive,eval_add,eval_mul,eval_C,
      deriv_L,eval_M,eval_V,eval_L]
    ring
  have hc : Continuous F := by unfold F; fun_prop
  change accum F 1 = _
  rw [accum_eq hc hd]
  unfold T
  ring

set_option maxHeartbeats 2000000 in
theorem moment_r5 (q w : ℝ) :
    intL (fun t => (primitive q w 0).eval t^5) = 8192*q*(46*q^4 + 41699*q^2*w^2 - 1692705*w^4)/468495027 := by
  let T := fun t : ℝ =>
      (-2706784157*w^5 / 6144)*t^24 +
      (175765205*q*w^4 / 1472)*t^23 +
      (-41503*w^3*(160*q^2 - 29491*w^2) / 512)*t^22 +
      (4235*q*w^2*(16*q^2 - 15015*w^2) / 96)*t^21 +
      (-77*w*(256*q^4 - 978208*q^2*w^2 + 68604459*w^4) / 1024)*t^20 +
      (q*(256*q^4 - 4977280*q^2*w^2 + 1796042325*w^4) / 1216)*t^19 +
      (5*w*(105216*q^4 - 156128896*q^2*w^2 + 4984468797*w^4) / 4608)*t^18 +
      (-q*(1216*q^4 - 9266880*q^2*w^2 + 1558909275*w^4) / 952)*t^17 +
      (-5*w*(114816*q^4 - 81137728*q^2*w^2 + 1016480157*w^4) / 2048)*t^16 +
      (q*(2176*q^4 - 8050112*q^2*w^2 + 575411655*w^4) / 672)*t^15 +
      (5*w*(18560*q^4 - 5933984*q^2*w^2 + 515529*w^4) / 256)*t^14 +
      (-25*q*(256*q^4 - 450800*q^2*w^2 + 5395047*w^4) / 1456)*t^13 +
      (-5*w*(78720*q^4 - 6979168*q^2*w^2 - 90894657*w^4) / 1536)*t^12 +
      (5*q*(1664*q^4 - 1044288*q^2*w^2 - 36411165*w^4) / 2464)*t^11 +
      (w*(22656*q^4 + 1527232*q^2*w^2 - 7203*w^4) / 256)*t^10 +
      (-q*(704*q^4 + 54880*q^2*w^2 - 4141725*w^4) / 504)*t^9 +
      (-5*w*(2816*q^4 + 671104*q^2*w^2 + 8060157*w^4) / 2048)*t^8 +
      (q*(768*q^4 + 344960*q^2*w^2 + 15306375*w^4) / 3136)*t^7 +
      (-5*w*(768*q^4 + 120736*q^2*w^2 + 1193297*w^4) / 1536)*t^6 +
      (7*q*w^2*(48*q^2 + 2695*w^2) / 32)*t^5 +
      (-49*w^3*(480*q^2 + 7007*w^2) / 1024)*t^4 +
      (1715*q*w^4 / 64)*t^3 +
      (-7203*w^5 / 512)*t^2
  let F := fun t : ℝ => L.derivative.eval t * (primitive q w 0).eval t^5
  have hd (t : ℝ) : HasDerivAt T (F t) t := by
    have ht := hasDerivAt_id' t
    refine (((ht.fun_pow 24).const_mul (-2706784157*w^5 / 6144))
      |>.fun_add ((ht.fun_pow 23).const_mul (175765205*q*w^4 / 1472))
      |>.fun_add ((ht.fun_pow 22).const_mul (-41503*w^3*(160*q^2 - 29491*w^2) / 512))
      |>.fun_add ((ht.fun_pow 21).const_mul (4235*q*w^2*(16*q^2 - 15015*w^2) / 96))
      |>.fun_add ((ht.fun_pow 20).const_mul (-77*w*(256*q^4 - 978208*q^2*w^2 + 68604459*w^4) / 1024))
      |>.fun_add ((ht.fun_pow 19).const_mul (q*(256*q^4 - 4977280*q^2*w^2 + 1796042325*w^4) / 1216))
      |>.fun_add ((ht.fun_pow 18).const_mul (5*w*(105216*q^4 - 156128896*q^2*w^2 + 4984468797*w^4) / 4608))
      |>.fun_add ((ht.fun_pow 17).const_mul (-q*(1216*q^4 - 9266880*q^2*w^2 + 1558909275*w^4) / 952))
      |>.fun_add ((ht.fun_pow 16).const_mul (-5*w*(114816*q^4 - 81137728*q^2*w^2 + 1016480157*w^4) / 2048))
      |>.fun_add ((ht.fun_pow 15).const_mul (q*(2176*q^4 - 8050112*q^2*w^2 + 575411655*w^4) / 672))
      |>.fun_add ((ht.fun_pow 14).const_mul (5*w*(18560*q^4 - 5933984*q^2*w^2 + 515529*w^4) / 256))
      |>.fun_add ((ht.fun_pow 13).const_mul (-25*q*(256*q^4 - 450800*q^2*w^2 + 5395047*w^4) / 1456))
      |>.fun_add ((ht.fun_pow 12).const_mul (-5*w*(78720*q^4 - 6979168*q^2*w^2 - 90894657*w^4) / 1536))
      |>.fun_add ((ht.fun_pow 11).const_mul (5*q*(1664*q^4 - 1044288*q^2*w^2 - 36411165*w^4) / 2464))
      |>.fun_add ((ht.fun_pow 10).const_mul (w*(22656*q^4 + 1527232*q^2*w^2 - 7203*w^4) / 256))
      |>.fun_add ((ht.fun_pow 9).const_mul (-q*(704*q^4 + 54880*q^2*w^2 - 4141725*w^4) / 504))
      |>.fun_add ((ht.fun_pow 8).const_mul (-5*w*(2816*q^4 + 671104*q^2*w^2 + 8060157*w^4) / 2048))
      |>.fun_add ((ht.fun_pow 7).const_mul (q*(768*q^4 + 344960*q^2*w^2 + 15306375*w^4) / 3136))
      |>.fun_add ((ht.fun_pow 6).const_mul (-5*w*(768*q^4 + 120736*q^2*w^2 + 1193297*w^4) / 1536))
      |>.fun_add ((ht.fun_pow 5).const_mul (7*q*w^2*(48*q^2 + 2695*w^2) / 32))
      |>.fun_add ((ht.fun_pow 4).const_mul (-49*w^3*(480*q^2 + 7007*w^2) / 1024))
      |>.fun_add ((ht.fun_pow 3).const_mul (1715*q*w^4 / 64))
      |>.fun_add ((ht.fun_pow 2).const_mul (-7203*w^5 / 512))).congr_deriv ?_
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

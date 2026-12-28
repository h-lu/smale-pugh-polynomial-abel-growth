module

public import SmalePugh.Proof.PartialMoment
import Mathlib.Tactic.Linarith

/-!
# Evaluation of the iterated eighth-order moment
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Cub
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Polynomial

set_option maxHeartbeats 2000000 in
theorem moment_folded (q w : ℝ) :
    intL (fun t => (primitive q w 0).eval t^2 * accL q w t) = 4096*q*(38*q^2 + 637*w^2)/712927215 := by
  have ha : Continuous (accL q w) := continuous_accum (by fun_prop)
  let T := fun t : ℝ =>
      (456533*w^3 / 640)*t^20 +
      (-9317*q*w^2 / 76)*t^19 +
      (11*w*(1104*q^2 - 501809*w^2) / 1728)*t^18 +
      (-q*(48*q^2 - 203819*w^2) / 357)*t^17 +
      (-w*(91372*q^2 - 14448973*w^2) / 2688)*t^16 +
      (2*q*(248*q^2 - 376075*w^2) / 735)*t^15 +
      (w*(151988*q^2 - 9196173*w^2) / 2352)*t^14 +
      (-3*q*(288*q^2 - 178997*w^2) / 637)*t^13 +
      (-w*(238712*q^2 - 3193183*w^2) / 4032)*t^12 +
      (q*(4416*q^2 - 859607*w^2) / 3234)*t^11 +
      (w*(82328*q^2 + 937517*w^2) / 3360)*t^10 +
      (-q*(304*q^2 + 7595*w^2) / 441)*t^9 +
      (-w*(2948*q^2 + 12495*w^2) / 1344)*t^8 +
      (4*q*(12*q^2 + 833*w^2) / 343)*t^7 +
      (-w*(92*q^2 + 5215*w^2) / 144)*t^6 +
      (71*q*w^2 / 15)*t^5 +
      (-w*(48*q^2 + 3353*w^2) / 384)*t^4 +
      (7*q*w^2 / 12)*t^3 +
      (-49*w^3 / 64)*t^2
  let F := fun t : ℝ => L.derivative.eval t * ((primitive q w 0).eval t^2 * accL q w t)
  have hd (t : ℝ) : HasDerivAt T (F t) t := by
    have ht := hasDerivAt_id' t
    refine (((ht.fun_pow 20).const_mul (456533*w^3 / 640))
      |>.fun_add ((ht.fun_pow 19).const_mul (-9317*q*w^2 / 76))
      |>.fun_add ((ht.fun_pow 18).const_mul (11*w*(1104*q^2 - 501809*w^2) / 1728))
      |>.fun_add ((ht.fun_pow 17).const_mul (-q*(48*q^2 - 203819*w^2) / 357))
      |>.fun_add ((ht.fun_pow 16).const_mul (-w*(91372*q^2 - 14448973*w^2) / 2688))
      |>.fun_add ((ht.fun_pow 15).const_mul (2*q*(248*q^2 - 376075*w^2) / 735))
      |>.fun_add ((ht.fun_pow 14).const_mul (w*(151988*q^2 - 9196173*w^2) / 2352))
      |>.fun_add ((ht.fun_pow 13).const_mul (-3*q*(288*q^2 - 178997*w^2) / 637))
      |>.fun_add ((ht.fun_pow 12).const_mul (-w*(238712*q^2 - 3193183*w^2) / 4032))
      |>.fun_add ((ht.fun_pow 11).const_mul (q*(4416*q^2 - 859607*w^2) / 3234))
      |>.fun_add ((ht.fun_pow 10).const_mul (w*(82328*q^2 + 937517*w^2) / 3360))
      |>.fun_add ((ht.fun_pow 9).const_mul (-q*(304*q^2 + 7595*w^2) / 441))
      |>.fun_add ((ht.fun_pow 8).const_mul (-w*(2948*q^2 + 12495*w^2) / 1344))
      |>.fun_add ((ht.fun_pow 7).const_mul (4*q*(12*q^2 + 833*w^2) / 343))
      |>.fun_add ((ht.fun_pow 6).const_mul (-w*(92*q^2 + 5215*w^2) / 144))
      |>.fun_add ((ht.fun_pow 5).const_mul (71*q*w^2 / 15))
      |>.fun_add ((ht.fun_pow 4).const_mul (-w*(48*q^2 + 3353*w^2) / 384))
      |>.fun_add ((ht.fun_pow 3).const_mul (7*q*w^2 / 12))
      |>.fun_add ((ht.fun_pow 2).const_mul (-49*w^3 / 64))).congr_deriv ?_
    simp only [F,primitive,eval_add,eval_mul,eval_C,
      deriv_L,eval_M,eval_V,eval_L,accL_formula]
    ring
  have hc : Continuous F := by unfold F; fun_prop
  change accum F 1 = _
  rw [accum_eq hc hd]
  unfold T
  ring

end
end SmalePugh.Proof.Cub
end

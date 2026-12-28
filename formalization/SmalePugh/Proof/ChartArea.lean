module

public import SmalePugh.Proof.AreaPrimitive
public import SmalePugh.Proof.Transport4
public import SmalePugh.Proof.MomentsBasic
import Mathlib.Tactic.Linarith

/-!
# The first transverse coefficient and the cubic primitive moments
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Cub
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Polynomial

theorem chart_s1 (x : Chart) :
    S1 x.P x.Q 1 = -8*x 2*x 6*(x 0^2 + x 1^2)/15 := by
  rw [P_column,Q_column,area_primitive]
  ring

theorem chart_four (x : Chart) (hx : x 0^2+x 1^2 = 1) (ha : x 7 = 0) (hb : x 8 = 0) :
    jet x.data 4 1 = 8*x 2*x 6/15 := by
  rw [Chart.data,ha,hb,end4 (PQ_ends x).1 (PQ_ends x).2,chart_s1,hx]
  ring

theorem d_moment (q w h : ℝ) : m 2 q w h = N q*h := by
  rw [moment_m2,N]
  ring

theorem m3_zero (q w : ℝ) : m 3 q w 0 = 512*q*(q^2-49*w^2)/105105 := by
  rw [moment_m3]
  ring

theorem ml_end : Moments.ends (-1) L := by norm_num [Moments.ends,eval_L]
theorem mu_end : Moments.ends (-1) U := by norm_num [Moments.ends,eval_U]

theorem Rp (x : Chart) : x.R = primitive (x 2) (x 3) 0 := by
  simp [Chart.R,primitive]

theorem chart_primitives (x : Chart) (hα : x 6 = 0) :
    x.P = C (x 0)*primitive (x 2) (x 3) 0 + C (x 4)*L ∧
    x.Q = C (x 1)*primitive (x 2) (x 3) 0 + C (x 5)*L := by
  simp [Chart.P,Chart.Q,Rp,hα]

theorem accum_start {F T : ℝ → ℝ} (hc : Continuous F) (h : T (-1) = 0)
    (hd : ∀ t, HasDerivAt T (F t) t) (t : ℝ) : accum F t = T t := by
  rw [accum_eq hc hd,h,sub_zero]

end
end SmalePugh.Proof.Cub
end

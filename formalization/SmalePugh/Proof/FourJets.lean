module

public import SmalePugh.Proof.FourDirections
import Mathlib.Tactic.Linarith

/-!
# Low jets of the divided coordinates, retaining the quadratic term
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Weight
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Cub Inverse Polynomial
open scoped ContDiff


theorem jet2 (x : Adapt) : jet x.pair 2 1 = -2*x 7 := by
  rw [Adapt.pair,adapt_P]
  exact (first_jets (primitive_ends _ _ _) (primitive_ends _ _ _) _ _).1

theorem jet3 (x : Adapt) : jet x.pair 3 1 = 4*(x 7)^2-2*x 6 := by
  rw [Adapt.pair,adapt_P]
  exact (first_jets (primitive_ends _ _ _) (primitive_ends _ _ _) _ _).2

theorem jet4 (x : Adapt) (g v : ℝ) :
    jet (insert4 x g v 0 0).pair 4 1 = -8*x 0*v/15 := by
  rw [Adapt.pair,adapt_P,Adapt.Q]
  simp only [insert4,Matrix.cons_val]
  rw [end4 (primitive_ends _ _ _) (primitive_ends _ _ _),area_primitive]
  ring

theorem jet5 (x : Adapt) (g : ℝ) :
    jet (insert4 x g 0 0 0).pair 5 1 =
      g*(x 3*m 2 (x 0) (x 1) (x 2)+g*N (x 0)) := by
  let R := primitive (x 0) (x 1) 0
  have hq : x.Q = C 1*R + C (x 2)*L := by simp [Adapt.Q,R,primitive]
  have hp : C (x 3)*x.Q+C g*L = C (x 3)*R + C (x 3*x 2+g)*L := by
    rw [hq,map_one,map_add,map_mul]; ring
  rw [pencil_eq,pencil,end5 _ (show Moments.ends (-1) x.Q from primitive_ends _ _ _),hp,hq,integral2,d_moment,N]
  · ring
  · simp [Moments.ends,(primitive_ends (x 0) (x 1) (x 2)).1,
      (primitive_ends (x 0) (x 1) (x 2)).2,Adapt.Q,ml_end.1,ml_end.2]

theorem tayB0 (x : Adapt) : tay (dB x) 0 0 = -2 := by
  refine param_tay lineB lineB_family x 0 (fun _ => -2) (by fun_prop) ?_ _
  intro t
  simp only [lineB,tay_I,show 0+2 = 2 from rfl,jet2]
  norm_num [insert4]; ring

theorem tayA0 (x : Adapt) : tay (dA x) 0 0 = 0 := by
  refine param_tay lineA lineA_family x 0 (fun _ => 0) (by fun_prop) ?_ _
  intro t
  simp only [lineA,tay_I,show 0+2 = 2 from rfl,jet2]
  norm_num [insert4]

theorem tayA1 (x : Adapt) : tay (dA x) 0 1 = -2 := by
  refine param_tay lineA lineA_family x 1 (fun _ => -2) (by fun_prop) ?_ _
  intro t
  simp only [lineA,tay_I,show 1+2 = 3 from rfl,jet3]
  norm_num [insert4]; ring

theorem tayV0 (x : Adapt) : tay (dV x) 0 0 = 0 := by
  refine param_tay lineV lineV_family x 0 (fun _ => 0) (by fun_prop) ?_ _
  intro t
  simp only [lineV,tay_I,show 0+2 = 2 from rfl,jet2]
  norm_num [insert4]

theorem tayV1 (x : Adapt) : tay (dV x) 0 1 = 0 := by
  refine param_tay lineV lineV_family x 1 (fun _ => 0) (by fun_prop) ?_ _
  intro t
  simp only [lineV,tay_I,show 1+2 = 3 from rfl,jet3]
  norm_num [insert4]

theorem tayV2 (x : Adapt) : tay (dV x) 0 2 = -8*(x 0:ℂ)/15 := by
  refine param_tay lineV lineV_family x 2 (fun _ => -8*(x 0:ℂ)/15) (by fun_prop) ?_ _
  intro t
  simp only [lineV,tay_I,show 2+2 = 4 from rfl,jet4]
  norm_num [insert4]; ring

theorem tayG0 (x : Adapt) : tay (dG x) 0 0 = 0 := by
  refine param_tay lineG lineG_family x 0 (fun _ => 0) (by fun_prop) ?_ _
  intro t
  simp only [lineG,tay_I,show 0+2 = 2 from rfl,jet2]
  norm_num [insert4]

theorem tayG1 (x : Adapt) : tay (dG x) 0 1 = 0 := by
  refine param_tay lineG lineG_family x 1 (fun _ => 0) (by fun_prop) ?_ _
  intro t
  simp only [lineG,tay_I,show 1+2 = 3 from rfl,jet3]
  norm_num [insert4]

theorem tayG2 (x : Adapt) : tay (dG x) 0 2 = 0 := by
  refine param_tay lineG lineG_family x 2 (fun _ => 0) (by fun_prop) ?_ _
  intro t
  simp only [lineG,tay_I,show 2+2 = 4 from rfl,jet4]
  norm_num [insert4]

theorem tayG3 (x : Adapt) : tay (dG x) 0 3 = (x 3:ℂ)*m 2 (x 0) (x 1) (x 2)+(x 4:ℂ)*N (x 0) := by
  refine param_tay lineG lineG_family x 3 (fun s => (x 3:ℂ)*m 2 (x 0) (x 1) (x 2)+s*N (x 0)) (by fun_prop) ?_ _
  intro t
  simp only [lineG,tay_I,show 3+2 = 5 from rfl,jet5]
  norm_num [insert4]

theorem dG_response (x : Adapt) (j : ℕ) :
    tay (dG x) 0 j = (response x.Q (x 3) (x 4) (j+2) 1:ℂ) := by
  refine param_tay lineG lineG_family x j
    (fun t => (response x.Q (x 3) t (j+2) 1:ℂ))
    (Complex.continuous_ofReal.comp ((continuous_response x.Q (x 3) (j+2)).comp
      (f := fun t => (t,1)) (by fun_prop))) ?_ _
  intro t
  simp only [lineG,pencil_eq,tay_I,response_endpoint x.Q (x 3) (primitive_ends _ _ _),
    zero_mul,Complex.ofReal_mul,Complex.ofReal_zero,sub_zero]

def ddG (x : Adapt) := paramDiff (paramDiff lineG) (x,x 4)

theorem ddG_family (x : Adapt) : HolomorphicFamily ddG x 0 := by
  have hf (p : Adapt × ℝ) : HolomorphicFamily (paramDiff lineG) p 0 :=
    holomorphic_paramDiff (lineG_family _) (lineG_family _)
  exact (holomorphic_paramDiff (hf _) (hf _)).comp (q := x) (u := fun y => (y,y 4))
    (by apply ContDiffAt.analyticAt; fun_prop)

theorem tayG (x : Adapt) (j : ℕ) :
    tay (dG x) 0 j = (response x.Q (x 3) 0 (j+2) 1:ℂ) + x 4*tay (ddG x) 0 j := by
  have he : tay (paramDiff lineG (x,0)) 0 j = (response x.Q (x 3) 0 (j+2) 1:ℂ) :=
    dG_response (insert4 x 0 0 0 0) j
  rw [← he,← tay_mul (ddG_family x).slice,ddG]
  simp_rw [paramDiff_spec]
  have hf (t : ℝ) := (holomorphic_paramDiff (lineG_family (x,t)) (lineG_family (x,0))).slice
  rw [dG,tay,tay,tay,iteratedDeriv_fun_sub (hf _).contDiffAt (hf _).contDiffAt,sub_div,
    add_sub_cancel]

end
end SmalePugh.Proof.Weight
end

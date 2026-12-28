module

public import SmalePugh.Proof.CommonRadius
import Mathlib.Tactic.Linarith

/-!
# The four monotone intervals of the limiting quartic
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Radical
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Polynomial Cub

def critical (x : ℝ) := x^3-58*x+64

theorem dY (x : ℝ) : HasDerivAt Y (-4*critical x) x := by
  have d := hasDerivAt_id' x
  convert (((((d.fun_pow 4).neg).fun_add ((d.fun_pow 2).const_mul 116)).sub
    (d.const_mul 256)).add_const 960) using 1
  · funext t; simp [Y]
  unfold critical; ring

theorem contY : Continuous Y := by unfold Y; fun_prop
theorem contG : Continuous G := by unfold G; fun_prop

theorem level (t : ℝ) : Y (11*t-1) = 1331*W.eval t ∧
    G (11*t-1) = 1331*(77*L.eval t-7*W.eval t) := by
  simp [Y,G,W,eval_U,eval_L]
  constructor <;> ring

@[simp] theorem leftY : Y (-12) = 0 := by norm_num [Y]
@[simp] theorem rightY : Y 10 = 0 := by norm_num [Y]

structure Hills where
  l : ℝ
  b : ℝ
  c : ℝ
  hl : l ∈ Ioo (-9 : ℝ) (-8)
  hb : b ∈ Ioo 1 (3/2)
  hc : c ∈ Ioo (34/5) 7
  factor : ∀ x, critical x = (x-l)*(x-b)*(x-c)

theorem hills : Nonempty Hills := by
  have h : Continuous critical := by unfold critical; fun_prop
  obtain ⟨l,hl,el⟩ := intermediate_value_Ioo (by norm_num : (-9:ℝ) ≤ -8)
    h.continuousOn (show 0 ∈ _ by norm_num [critical])
  obtain ⟨b,hb,eb⟩ := intermediate_value_Ioo' (by norm_num : (1:ℝ) ≤ 3/2)
    h.continuousOn (show 0 ∈ _ by norm_num [critical])
  obtain ⟨c,hc,ec⟩ := intermediate_value_Ioo (by norm_num : (34/5:ℝ) ≤ 7)
    h.continuousOn (show 0 ∈ _ by norm_num [critical])
  refine ⟨l,b,c,hl,hb,hc,fun x => ?_⟩
  have h₁ : b^2+b*l+l^2-58 = 0 := by
    apply mul_left_cancel₀ (show b-l ≠ 0 by linarith [hl.2,hb.1])
    unfold critical at *
    linear_combination eb - el
  have h₂ : c^2+c*l+l^2-58 = 0 := by
    apply mul_left_cancel₀ (show c-l ≠ 0 by linarith [hl.2,hc.1])
    unfold critical at *
    linear_combination ec - el
  have h₃ : c+b+l = 0 := by
    apply mul_left_cancel₀ (show c-b ≠ 0 by linarith [hb.2,hc.1])
    linear_combination h₂ - h₁
  unfold critical at el ⊢
  linear_combination el + (x-l)*h₁ + (x-l)*(x-b)*h₃

namespace Hills
variable (h : Hills)

theorem lb : h.l < h.b := by linarith [h.hl.2,h.hb.1]
theorem bc : h.b < h.c := by linarith [h.hb.2,h.hc.1]
theorem lc : h.l < h.c := h.lb.trans h.bc
theorem left : -12 < h.l := by linarith [h.hl.1]
theorem right : h.c < 10 := by linarith [h.hc.2]

theorem up1 : StrictMonoOn Y (Icc (-12) h.l) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc ..) contY.continuousOn
  rw [interior_Icc]
  intro x hx
  rw [(dY x).deriv,h.factor]
  exact mul_pos_of_neg_of_neg (by norm_num)
    (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (sub_neg.mpr hx.2)
      (sub_neg.mpr (hx.2.trans h.lb))) (sub_neg.mpr (hx.2.trans h.lc)))

theorem down2 : StrictAntiOn Y (Icc h.l h.b) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc ..) contY.continuousOn
  rw [interior_Icc]
  intro x hx
  rw [(dY x).deriv,h.factor]
  exact mul_neg_of_neg_of_pos (by norm_num)
    (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (sub_pos.mpr hx.1)
      (sub_neg.mpr hx.2)) (sub_neg.mpr (hx.2.trans h.bc)))

theorem up3 : StrictMonoOn Y (Icc h.b h.c) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc ..) contY.continuousOn
  rw [interior_Icc]
  intro x hx
  rw [(dY x).deriv,h.factor]
  exact mul_pos_of_neg_of_neg (by norm_num)
    (mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr (h.lb.trans hx.1))
      (sub_pos.mpr hx.1)) (sub_neg.mpr hx.2))

theorem down4 : StrictAntiOn Y (Icc h.c 10) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc ..) contY.continuousOn
  rw [interior_Icc]
  intro x hx
  rw [(dY x).deriv,h.factor]
  exact mul_neg_of_neg_of_pos (by norm_num)
    (mul_pos (mul_pos (sub_pos.mpr (h.lc.trans hx.1))
      (sub_pos.mpr (h.bc.trans hx.1))) (sub_pos.mpr hx.1))

end Hills

end
end SmalePugh.Proof.Radical
end

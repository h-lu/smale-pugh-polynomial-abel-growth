module

public import SmalePugh.Proof.OuterLevels
import Mathlib.Tactic.Linarith

/-!
# Two changes in the middle four-preimage range
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Radical
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Polynomial Cub

theorem four_changes_aux : ∃ s ∈ Ioo (5:ℝ) 6, ∃ t ∈ Ioo (9:ℝ) 10,
    ∀ r, fourSign r = 7*(r^2-s^2)*(r^2-t^2) := by
  have hc : Continuous fourSign := by unfold fourSign; fun_prop
  obtain ⟨s,hs,es⟩ := intermediate_value_Ioo' (by norm_num : (5:ℝ) ≤ 6)
    hc.continuousOn (show 0 ∈ _ by norm_num [fourSign])
  obtain ⟨t,ht,et⟩ := intermediate_value_Ioo (by norm_num : (9:ℝ) ≤ 10)
    hc.continuousOn (show 0 ∈ _ by norm_num [fourSign])
  have he : 7*(t^2+s^2) - 828 = 0 := by
    apply mul_left_cancel₀ (show t^2-s^2 ≠ 0 by nlinarith [hs.1,hs.2,ht.1])
    unfold fourSign at *
    linear_combination et - es
  refine ⟨s,hs,t,ht,fun r => ?_⟩
  unfold fourSign at *
  linear_combination es + (r^2-s^2)*he

namespace Inverses
variable {h : Hills} (d : Inverses h)

def span (y : ℝ) := -(d.a.inv y+d.c.inv y)

theorem span_cont : Continuous d.span := (d.a.cont.add d.c.cont).neg

theorem span_pos (y : ℝ) : 0 < d.span y := by
  unfold span; linarith [(d.a.mem y).2,(d.c.mem y).2,h.hl.2,h.hc.2]

theorem span_left : 10 < d.span (Y h.b) := by
  rw [span,d.c.recover (left_mem_Icc.mpr h.bc.le)]
  linarith [d.a_low,h.hb.2]

theorem span_right : d.span (Y h.c) < 5 := by
  rw [span,d.c.recover (right_mem_Icc.mpr h.bc.le)]
  linarith [d.a_high,h.hc.1]

theorem span_strict : StrictAntiOn d.span (Icc (Y h.b) (Y h.c)) := by
  have ha : Icc (Y h.b) (Y h.c) ⊆ Icc 0 (Y h.l) :=
    Icc_subset_Icc h.bottom.1.le h.high.le
  intro u hu v hv huv
  apply neg_lt_neg
  apply add_lt_add
  · apply (h.up1.lt_iff_lt (d.a.mem _) (d.a.mem _)).mp
    rwa [d.a.value (ha hu),d.a.value (ha hv)]
  · apply (h.up3.lt_iff_lt (d.c.mem _) (d.c.mem _)).mp
    rwa [d.c.value hu,d.c.value hv]

theorem middle_diff {y : ℝ} (hy : y ∈ Ioo (Y h.b) (Y h.c)) :
    d.span y * d.diff y = -4 * fourSign (d.span y) := by
  have ha := d.a.value (show y ∈ Icc 0 (Y h.l) from
    ⟨(h.bottom.1.trans hy.1).le,(hy.2.trans h.high).le⟩)
  have hb := d.b.value (show y ∈ Icc (Y h.b) (Y h.l) from ⟨hy.1.le,(hy.2.trans h.high).le⟩)
  have hc := d.c.value (Ioo_subset_Icc_self hy)
  have hd := d.d.value (show y ∈ Icc 0 (Y h.c) from ⟨(h.bottom.1.trans hy.1).le,hy.2.le⟩)
  have h₁ : d.a.inv y < h.l := (h.up1.lt_iff_lt (d.a.mem _)
    (right_mem_Icc.mpr h.left.le)).mp (ha.trans_lt (hy.2.trans h.high))
  have h₂ : d.b.inv y < h.b := (h.down2.lt_iff_gt (right_mem_Icc.mpr h.lb.le)
    (d.b.mem _)).mp (hy.1.trans_eq hb.symm)
  have h₃ : d.c.inv y < h.c := (h.up3.lt_iff_lt (d.c.mem _)
    (right_mem_Icc.mpr h.bc.le)).mp (hc.trans_lt hy.2)
  exact four_diff (h₁.trans_le (d.b.mem y).1) (h₂.trans_le (d.c.mem y).1)
    (h₃.trans_le (d.d.mem y).1) (ha.trans hb.symm) (ha.trans hc.symm) (ha.trans hd.symm)

theorem product_sign {y z : ℝ} (hy : y ∈ Icc (Y h.b) (Y h.c))
    (hz : z ∈ Icc (Y h.b) (Y h.c)) :
    (d.span y^2-d.span z^2)*(y-z) ≤ 0 := by
  rcases le_total y z with he|he
  · exact mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr (pow_le_pow_left₀ (d.span_pos _).le (d.span_strict.antitoneOn hy hz he) _))
      (sub_nonpos.mpr he)
  · exact mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (pow_le_pow_left₀ (d.span_pos _).le (d.span_strict.antitoneOn hz hy he) _))
      (sub_nonneg.mpr he)

theorem middle_sign :
    ∃ u ∈ Ioo (Y h.b) (Y h.c), ∃ v ∈ Ioo (Y h.b) (Y h.c), u < v ∧
      ∀ y ∈ Ioo (Y h.b) (Y h.c), d.diff y*(y-u)*(y-v) ≤ 0 := by
  obtain ⟨s,hs,t,ht,hf⟩ := four_changes_aux
  have hi := intermediate_value_Ioo' h.low.le d.span_cont.continuousOn
  obtain ⟨u,hu,eu⟩ := hi (show t ∈ _ from ⟨by linarith [d.span_right,ht.1],ht.2.trans d.span_left⟩)
  obtain ⟨v,hv,ev⟩ := hi (show s ∈ _ from ⟨d.span_right.trans hs.1,by linarith [d.span_left,hs.2]⟩)
  subst s t
  refine ⟨u,hu,v,hv,?_,fun y hy => ?_⟩
  · exact (d.span_strict.lt_iff_gt (Ioo_subset_Icc_self hv) (Ioo_subset_Icc_self hu)).mp
      (by linarith [hs.2,ht.1])
  apply nonpos_of_mul_nonpos_right _ (d.span_pos y)
  rw [← mul_assoc,← mul_assoc,d.middle_diff hy,hf]
  have hp := mul_nonneg_of_nonpos_of_nonpos
    (d.product_sign (Ioo_subset_Icc_self hy) (Ioo_subset_Icc_self hu))
    (d.product_sign (Ioo_subset_Icc_self hy) (Ioo_subset_Icc_self hv))
  linear_combination 28*hp

end Inverses

end
end SmalePugh.Proof.Radical
end

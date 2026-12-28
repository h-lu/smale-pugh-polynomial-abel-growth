module

public import SmalePugh.Proof.HighFiber
import Mathlib.Tactic.Linarith

/-!
# Endpoint cancellations and the two outer level ranges
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Radical
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Polynomial Cub

namespace Inverses
variable {h : Hills} (d : Inverses h)

def diff (y : ℝ) :=
  G (d.a.inv y) - G (d.b.inv y) + G (d.c.inv y) - G (d.d.inv y)

theorem cont : Continuous d.diff :=
  (((contG.comp d.a.cont).sub (contG.comp d.b.cont)).add
    (contG.comp d.c.cont)).sub (contG.comp d.d.cont)

theorem below {y : ℝ} (hy : y ≤ Y h.b) : d.b.inv y = h.b ∧ d.c.inv y = h.b := by
  exact ⟨d.b.cap (right_mem_Icc.mpr h.lb.le) (max_eq_left ((min_le_right ..).trans hy)).symm,
    d.c.cap (left_mem_Icc.mpr h.bc.le) (max_eq_left ((min_le_right ..).trans hy)).symm⟩

theorem above {y : ℝ} (hy : Y h.c ≤ y) : d.c.inv y = h.c ∧ d.d.inv y = h.c := by
  constructor
  · apply d.c.cap (right_mem_Icc.mpr h.bc.le)
    rw [min_eq_left hy,max_eq_right h.low.le]
  · apply d.d.cap (left_mem_Icc.mpr h.right.le)
    rw [min_eq_left hy,max_eq_right (h.bottom.1.trans h.low).le]

theorem first_left : d.a.inv 0 = -12 := by
  simpa only [leftY] using d.a.recover (left_mem_Icc.mpr h.left.le)
theorem last_right : d.d.inv 0 = 10 := by
  simpa only [rightY] using d.d.recover (right_mem_Icc.mpr h.right.le)

theorem start : d.diff 0 = 0 := by
  obtain ⟨eb,ec⟩ := d.below h.bottom.1.le
  rw [diff,eb,ec,first_left,last_right,sub_add_cancel]
  norm_num [G]

theorem finish : d.diff (Y h.l) = 0 := by
  obtain ⟨ec,ed⟩ := d.above h.high.le
  rw [diff,ec,ed,d.a.recover (right_mem_Icc.mpr h.left.le),
    d.b.recover (left_mem_Icc.mpr h.lb.le)]
  ring

theorem a_low : d.a.inv (Y h.b) < -23/2 := by
  have ht : (-23/2:ℝ) ∈ Icc (-12) h.l := ⟨by norm_num,by linarith [h.hl.1]⟩
  apply (h.up1.lt_iff_lt (d.a.mem _) ht).mp
  rw [d.a.value ⟨h.bottom.1.le,(h.low.trans h.high).le⟩]
  exact h.bottom.2.trans (by norm_num [Y])

theorem a_high : -23/2 < d.a.inv (Y h.c) := by
  have ht : (-23/2:ℝ) ∈ Icc (-12) h.l := ⟨by norm_num,by linarith [h.hl.1]⟩
  apply (h.up1.lt_iff_lt ht (d.a.mem _)).mp
  rw [d.a.value ⟨(h.bottom.1.trans h.low).le,h.high.le⟩]
  exact (by norm_num [Y] : Y (-23/2) < 2400).trans h.peak.1

theorem low_neg {y : ℝ} (hy : y ∈ Ioc 0 (Y h.b)) : d.diff y < 0 := by
  obtain ⟨eb,ec⟩ := d.below hy.2
  rw [diff,eb,ec,sub_add_cancel]
  have ha := d.a.value (show y ∈ Icc 0 (Y h.l) from ⟨hy.1.le,hy.2.trans (h.low.trans h.high).le⟩)
  have hd := d.d.value (show y ∈ Icc 0 (Y h.c) from ⟨hy.1.le,hy.2.trans h.low.le⟩)
  have hl : d.a.inv y < -11 := by
    apply (h.up1.lt_iff_lt (d.a.mem _) (show (-11:ℝ) ∈ Icc (-12) h.l from
      ⟨by norm_num,by linarith [h.hl.1]⟩)).mp
    rw [ha]
    exact (hy.2.trans_lt h.bottom.2).trans (by norm_num [Y])
  have hr : 9 < d.d.inv y := by
    apply (h.down4.lt_iff_gt (d.d.mem _) (show (9:ℝ) ∈ Icc h.c 10 from
      ⟨by linarith [h.hc.2],by norm_num⟩)).mp
    rw [hd]
    exact (hy.2.trans_lt h.bottom.2).trans (by norm_num [Y])
  exact pair_small (by linarith) (ha.trans hd.symm) (ha.symm ▸ hy.1)
    ⟨by linarith [(d.d.mem y).2],by linarith [(d.a.mem y).1]⟩

theorem high_sign {y s : ℝ} (hy : y ∈ Ico (Y h.c) (Y h.l))
    (hs : 15 < s) (hz : pairSign s = 0) :
    0 ≤ d.diff y * (y - pairLevel s) := by
  obtain ⟨ec,ed⟩ := d.above hy.1
  rw [diff,ec,ed,add_sub_cancel_right]
  have ha := d.a.value (show y ∈ Icc 0 (Y h.l) from
    ⟨(h.bottom.1.trans h.low).le.trans hy.1,hy.2.le⟩)
  have hb := d.b.value (show y ∈ Icc (Y h.b) (Y h.l) from ⟨h.low.le.trans hy.1,hy.2.le⟩)
  have hl : d.a.inv y < h.l :=
    (h.up1.lt_iff_lt (d.a.mem _) (right_mem_Icc.mpr h.left.le)).mp (ha.trans_lt hy.2)
  have hr : d.b.inv y < -2 := by
    apply (h.down2.lt_iff_gt (show (-2:ℝ) ∈ Icc h.l h.b from
      ⟨by linarith [h.hl.2],by linarith [h.hb.1]⟩) (d.b.mem _)).mp
    rw [hb]
    exact (by norm_num [Y] : Y (-2) < 2400).trans_le (h.peak.1.le.trans hy.1)
  have ep := pair_large (hl.trans_le (d.b.mem y).1) (ha.trans hb.symm)
    (by linarith [h.hl.2]) hs hz
  rwa [ha] at ep

end Inverses

end
end SmalePugh.Proof.Radical
end

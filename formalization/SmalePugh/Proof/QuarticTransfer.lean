module

public import SmalePugh.Proof.JoinBranches
import Mathlib.Tactic.Linarith

/-!
# Elimination of the common quartic level in the alternating sum
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Radical
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Polynomial Cub

variable {h : Hills} (d : Inverses h)

theorem balanced (y : ℝ) :
    Y (d.a.inv y)-Y (d.b.inv y)+Y (d.c.inv y)-Y (d.d.inv y) = 0 := by
  rcases le_or_gt y (Y h.b) with hb|hb
  · obtain ⟨ha,he⟩ := d.below hb
    rw [ha,he,sub_add_cancel,d.a.eq,d.d.eq,min_eq_right (hb.trans (h.low.trans h.high).le),
      min_eq_right (hb.trans h.low.le),sub_self]
  rcases le_or_gt (Y h.c) y with hc|hc
  · obtain ⟨ha,he⟩ := d.above hc
    have hp := le_min (h.low.trans h.high).le hb.le
    rw [ha,he,add_sub_cancel_right,d.a.eq,d.b.eq,max_eq_right hp,
      max_eq_right (h.bottom.1.le.trans hp),sub_self]
  rw [d.a.value ⟨(h.bottom.1.trans hb).le,(hc.trans h.high).le⟩,
    d.b.value ⟨hb.le,(hc.trans h.high).le⟩,d.c.value ⟨hb.le,hc.le⟩,
    d.d.value ⟨(h.bottom.1.trans hb).le,hc.le⟩]
  ring

theorem cancel_level (y : ℝ) :
    1331*77*(L.eval (time (d.a.inv y))-L.eval (time (d.b.inv y))+
      L.eval (time (d.c.inv y))-L.eval (time (d.d.inv y))) = d.diff y := by
  unfold Inverses.diff
  linear_combination level_L (d.a.inv y) - level_L (d.b.inv y) +
    level_L (d.c.inv y) - level_L (d.d.inv y) + 7*balanced d y

theorem quartic_transfer (s : Scale h) (k : Test) :
    (∫ z in s.rad 0..s.rad (Y h.l), d.diff (s.levelAt z)*k.R z) =
      -(1331*77)*(∫ t in (-1:ℝ)..1, s.field k t) := by
  rw [s.branches k d,neg_mul_neg,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro z _
  dsimp only
  rw [← cancel_level]
  unfold Scale.joined Scale.pulled
  ring

end
end SmalePugh.Proof.Radical
end

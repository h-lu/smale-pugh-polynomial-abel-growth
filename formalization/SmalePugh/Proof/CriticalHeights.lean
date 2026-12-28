module

public import SmalePugh.Proof.RadicalTail
import Mathlib.Tactic.Linarith

/-!
# Critical values on the convex branch of the normalized curve
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.PF
open SmalePugh.Support
@[expose] public section

open Bern

open Cubic Cubic.Kernels Polynomial


variable {K : ℝ → Vec} {a : Vec} {y : ℝ}

namespace Regular

theorem tilt_increasing (h : Regular K) (hz : a 2 < 0) :
    StrictMonoOn (tilting K a) (Ici 0) := by
  apply mono_if_positive (h.tilt_analytic _).continuousOn
  intro x hx
  rw [h.tilt_deriv _ hx.le]
  exact mul_pos_of_neg_of_neg hz (h.bend_neg hx.le)

theorem below_limit (h : Regular K) (hp : 0 < a 0) (hz : a 2 < 0) (hy : 0 ≤ y)
    (he : combo K a y = 0) {z : ℝ} (hz' : y ≤ z) :
    normalized K a z < a 0 := by
  have ha := h.norm_analytic a
  have hm := h.tilt_increasing hz
  have he' := (mul_eq_zero.mp ((h.combo_eq a hy).symm.trans he)).resolve_left (h.positive hy).ne'
  by_contra! hf
  have hpos : normalized K a y < normalized K a z := by rw [he']; exact hp.trans_le hf
  have hlt := hz'.lt_of_ne (fun e => hpos.ne (congrArg (normalized K a) e))
  obtain ⟨w,hw,hd⟩ := derivative_between ha hy hlt hpos
  have hw' := hy.trans hw.1.le
  have hl : StrictMonoOn (normalized K a) (Ici z) := by
    refine mono_if_positive (ha.continuousOn.mono (Ici_subset_Ici.mpr (hy.trans hz'))) ?_
    intro u hu
    have hu' := (hy.trans hz').trans hu.le
    exact (h.tilt_pos hu').mpr (((h.tilt_pos hw').mp hd).trans (hm hw' hu' (hw.2.trans hu)))
  exact (mono_lt_limit hl (h.norm_limit a)).not_ge hf

theorem critical_height (h : Regular K) (hp : 0 < a 0) (hz : a 2 < 0) (hy : 0 ≤ y)
    (he : combo K a y = 0) : a 0*F 1 y < level a y := by
  let g := fun t => level a t-a 0*F 1 t
  have hc : Continuous g := (level_cont _).sub (continuous_const.mul (level_cont _))
  have hd : StrictAntiOn g (Ici y) := by
    refine anti_if_negative hc.continuousOn ?_
    intro z hz'
    have hu := hy.trans_lt hz'
    have hd := (h.level_rate a hu).sub ((level_deriv 1 hu).const_mul (a 0))
    change deriv (level a - fun t => a 0*F 1 t) z < 0
    rw [hd.deriv,← show K z 0 = raw 1 z from h.eq z hu 0,h.combo_eq _ hu.le]
    have hh := mul_lt_mul_of_pos_left (h.below_limit hp hz hy he hz'.le)
      (mul_pos hu (h.positive hu.le))
    linarith
  exact sub_pos.mp (anti_gt_limit (f := g) (a := y) hd (level_residual a))

theorem critical_positive (h : Regular K) (hp : 0 < a 0) (hz : a 2 < 0) (hy : 0 ≤ y)
    (he : combo K a y = 0) : 0 < level a y :=
  (mul_pos hp (level_pos y)).trans (h.critical_height hp hz hy he)

theorem zero_final (h : Regular K) (ha : a ≠ 0) (hb : a 0 = 0) :
    ∀ᶠ t in atTop, level a t * combo K a t < 0 := by
  have hh := (encard_le_zeros (h.combo_analytic a)).trans (h.one ha hb)
  have hfin : {z ∈ Ici (0:ℝ) | combo K a z = 0}.Finite := by
    by_contra h
    exact (hh.trans_lt ENat.one_lt_top).ne (encard_eq_top h)
  obtain ⟨b,hb'⟩ := hfin.bddAbove
  have hn : ∀ z ∈ Ioi (max b 0), combo K a z ≠ 0 :=
    fun z hz he => (lt_of_le_of_lt (le_max_left _ _) hz).not_ge
      (hb' (show z ∈ {z ∈ Ici (0:ℝ) | combo K a z = 0} from
        ⟨le_trans (le_max_right _ _) (le_of_lt hz),he⟩))
  have hc := (h.combo_analytic a).continuousOn.mono
    (show Ioi (max b 0) ⊆ Ici (0:ℝ) from fun _ hz => le_trans (le_max_right _ _) (le_of_lt hz))
  filter_upwards [eventually_gt_atTop (max b 0)] with t ht
  have hp : 0 < t := (le_max_right _ _).trans_lt ht
  have hf : Continuous (level a) := level_cont _
  rcases constant_sign isPreconnected_Ioi hc hn with hv|hv
  · exact mul_neg_of_neg_of_pos (mono_lt_limit (mono_if_positive hf.continuousOn fun z hz => by
      rw [(h.level_rate a (hp.trans hz)).deriv]
      exact mul_pos (hp.trans hz) (hv z (ht.trans hz))) (level_zero hb)) (hv _ ht)
  exact mul_neg_of_pos_of_neg (anti_gt_limit (anti_if_negative hf.continuousOn fun z hz => by
    rw [(h.level_rate a (hp.trans hz)).deriv]
    exact mul_neg_of_pos_of_neg (hp.trans hz) (hv z (ht.trans hz))) (level_zero hb)) (hv _ ht)

end Regular

end
end SmalePugh.Proof.PF
end

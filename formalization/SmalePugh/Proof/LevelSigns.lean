module

public import SmalePugh.Proof.MiddleLevels
import Mathlib.Tactic.Linarith

/-!
# Three sign changes for the primitive of the pushed-forward signed measure
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Radical
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Polynomial Cub

variable {h : Hills}

structure Nodes (d : Inverses h) where
  u : ℝ
  v : ℝ
  w : ℝ
  hu : 0 < u
  huv : u < v
  hvw : v < w
  hw : w < Y h.l
  sign : ∀ y ∈ Icc 0 (Y h.l), 0 ≤ d.diff y * (y-u) * (y-v) * (y-w)

theorem nodes (d : Inverses h) : Nonempty (Nodes d) := by
  obtain ⟨u,hu,v,hv,huv,hm⟩ := d.middle_sign
  obtain ⟨s,hs,hz,ht⟩ := last_change
  have hcw := h.peak.2.trans ht.1
  refine ⟨u,v,pairLevel s,h.bottom.1.trans hu.1,huv,hv.2.trans hcw,
    ht.2.trans h.top,fun y hy => ?_⟩
  rcases hy.1.eq_or_lt with h0|h0
  · rw [← h0,d.start]; simp
  rcases hy.2.eq_or_lt with h₁|h₁
  · rw [h₁,d.finish]; simp
  rcases le_or_gt y (Y h.b) with hl|hl
  · have hd := d.low_neg ⟨h0,hl⟩
    exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg_of_nonpos_of_nonpos hd.le (sub_nonpos.mpr (hl.trans hu.1.le)))
      (sub_nonpos.mpr (hl.trans hv.1.le)))
      (sub_nonpos.mpr (hl.trans (h.low.trans hcw).le))
  rcases lt_or_ge y (Y h.c) with hc|hc
  · exact mul_nonneg_of_nonpos_of_nonpos (hm y ⟨hl,hc⟩)
      (sub_nonpos.mpr (hc.trans hcw).le)
  have hw := d.high_sign ⟨hc,h₁⟩ hs.1 hz
  have he := mul_nonneg (mul_nonneg hw (sub_nonneg.mpr (hu.2.le.trans hc)))
    (sub_nonneg.mpr (hv.2.le.trans hc))
  convert he using 1; ring

end
end SmalePugh.Proof.Radical
end

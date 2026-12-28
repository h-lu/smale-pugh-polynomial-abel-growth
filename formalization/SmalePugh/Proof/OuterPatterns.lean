module

public import SmalePugh.Proof.ScaleReferences
import Mathlib.Tactic.Linarith

/-!
# Amplitude at the common entry and large-amplitude brackets on both branches
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Scales
open SmalePugh.Support
@[expose] public section


open Polynomial Nodes Kinetics Gaps Support.Growth Real

namespace Chosen
variable {d : Construction} (a : Chosen d)


open Generic

variable {R : ℝ}

theorem local_at_zero {F : ℝ → ℝ → ℝ} {f : ℝ → ℝ} (h : LocalLimit pointFilter F f) :
    Tendsto (fun δ => F δ 0) pointFilter (𝓝 (f 0)) :=
  (h 0).comp (tendsto_id.prodMk (tendsto_const_nhds (x := (0:ℝ))))

theorem entry (i : Bool) (M : ℝ) :
    Tendsto (fun δ => √(a.U i δ 0 + d.unitHeight δ ^ 2*M)) pointFilter
      (𝓝 (d.b.H.eval 0)) := by
  have hu : Tendsto (fun δ => a.U i δ 0) pointFilter (𝓝 (d.b.H.eval 0 ^ 2)) :=
    local_at_zero (a.U_limit i)
  have ht := (hu.add ((d.unit_small.pow 2).mul_const M)).sqrt
  rw [zero_pow (show 2 ≠ 0 by decide),zero_mul,add_zero,sqrt_sq d.b.start.le] at ht
  exact ht

theorem ready (i : Bool) (hp : 0 < R) (hr : R*d.b.H.eval 0 < 1) :
    Ready pointFilter a.pair
      (fun δ => kernelField false (Generic.speed (a.pair δ) (sgn i) (d.unitHeight δ))
        (height (a.U i δ) (d.unitHeight δ)))
      (fun δ => secondX (a.U i δ) (d.unitHeight δ) (sgn i))
      (-sgn i) (fun _ => outer (sgn i) R) := by
  constructor
  · filter_upwards [unit_pos d,a.reference i] with δ hd h
    exact ⟨second_chart (sgn_mem i) hd h,rfl⟩
  intro M
  filter_upwards [unit_pos d,a.reference i,((a.entry i M).const_mul R).eventually (gt_mem_nhds hr)]
    with δ hd h hu z hz
  have ht : 0 < a.U i δ 0 + d.unitHeight δ ^ 2*z :=
    add_pos_of_nonneg_of_pos (h.nonneg _ (left_mem_Icc.mpr zero_le_one))
      (mul_pos (sq_pos_of_pos hd) hz.1)
  change R < sgn i * (sgn i / √(a.U i δ 0 + d.unitHeight δ ^ 2*z))
  rw [← mul_div_assoc,sq_sign (sgn_mem _),lt_div_iff₀ (sqrt_pos.mpr ht)]
  refine lt_of_le_of_lt ?_ hu
  exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt (add_le_add_right
    (mul_le_mul_of_nonneg_left hz.2 (sq_nonneg _)) _)) hp.le

theorem large_patterns (i : Bool) (hp : 0 < R) (hr : R*d.b.H.eval 0 < 1) :
    ∀ᶠ δ in pointFilter, Pattern (a.pair δ) (outer (sgn i) R) (2^d.n-1) :=
  (a.layers i).pattern d.p.alt (a.ready i hp hr)

end Chosen

end
end SmalePugh.Proof.Scales
end

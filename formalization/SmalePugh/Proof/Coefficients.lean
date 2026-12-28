module

public import SmalePugh.Proof.AxisFamily
public import SmalePugh.Proof.Variation10
import Mathlib.Tactic.Linarith

/-!
# All branches of the divided jet calculation
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Cub
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Polynomial

theorem K_nine (n q w : ℝ) (hn : n^2 = 1) : K (frame 0 n q w 0 0) 9 = 0 := by
  refine extend_nonzero (f := fun s => K (frame 0 n s w 0 0) 9)
    ((K_continuous _).comp (frame_cont continuous_const continuous_const continuous_id
      continuous_const continuous_const continuous_const)) continuous_const ?_ q
  intro s hs
  have e := K_axis_value n s w hn 7 0
  have hne : n ≠ 0 := by intro h; rw [h] at hn; norm_num at hn
  apply mul_left_cancel₀ (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (mul_ne_zero hs hne)))
  rw [e,variation_end9 0 (axis_ends ..)]
  simp

theorem K_ten (n q w : ℝ) (hn : n^2 = 1) :
    K (frame 0 n q w 0 0) 10 = ((-1024*n^3*w*(819*w^2-19*q^2)/415701 : ℝ) : ℂ) := by
  refine extend_nonzero (f := fun s => K (frame 0 n s w 0 0) 10)
    (g := fun s => ((-1024*n^3*w*(819*w^2-19*s^2)/415701 : ℝ) : ℂ))
    ((K_continuous _).comp (frame_cont continuous_const continuous_const continuous_id
      continuous_const continuous_const continuous_const)) (by fun_prop) ?_ q
  intro s hs
  have e := K_axis_value n s w hn 8 0
  have hne : n ≠ 0 := by intro h; rw [h] at hn; norm_num at hn
  apply mul_left_cancel₀ (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (mul_ne_zero hs hne)))
  rw [e,variation_end10 0 (axis_ends ..),axis_moment,m,moment_r4]
  push_cast; ring

theorem coefficients : Coefficients := by
  refine ⟨obstruction_pos,?_⟩
  intro x hx
  refine ⟨(chart_first x).1,(chart_first x).2,fun ha hb =>
    ⟨chart_four x hx.1 ha hb,fun hα => ⟨K_spec x hx.1 hα ha hb,K_five x hx.1,fun hg =>
      ⟨K_six x hx.1 hg,fun hh => ⟨K_seven x hx.1 hg hh,K_eight x hx.1 hg hh⟩,
        fun hu hh => ⟨K_eight_axis x hx.1 hg hu hh,?_⟩⟩⟩⟩⟩
  have hn := hx.1
  rw [hu,zero_pow two_ne_zero,zero_add] at hn
  rw [K_frame x 9,K_frame x 10,hu,hg,hh]
  exact ⟨K_nine _ _ _ hn,K_ten _ _ _ hn⟩

end
end SmalePugh.Proof.Cub
end

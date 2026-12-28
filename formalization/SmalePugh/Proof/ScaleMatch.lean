module

public import SmalePugh.Proof.GroundMotion
public import SmalePugh.Proof.SegmentExtension
import Mathlib.Tactic.Linarith

/-!
# Exact matching at the four interior sites and at the endpoint for both signs
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Scales
open SmalePugh.Support
@[expose] public section


open Polynomial Nodes Kinetics Gaps Support.Growth Real

namespace Construction
variable (d : Construction)


theorem residual_cont :
    ∀ᶠ w : ℝ × Control in pointFilter ×ˢ 𝓝 (0:Control),
      ContinuousAt (d.residual w.1) w.2 := by
  filter_upwards [tendsto_fst.eventually self_mem_nhdsWithin] with w hw
  apply continuousAt_pi.mpr
  rintro ⟨i,j⟩
  have hp : 0 < w.1 := hw
  have he := (d.fixed w.1 i 0 (tendsto_id (x := 𝓝 w.2))).limit hp (d.τ_pos hp) (d.h w.1)
    (stop_mem d.b.s j) (left_mem_Icc.mpr zero_le_one) (tendsto_const_nhds (x := d.aim w.1 i j))
  exact (he.sub_const (d.ideal i 0)).div_const (d.θ w.1)

theorem residual_limit :
    ∀ᶠ v in 𝓝 (0:Control), Tendsto (Function.uncurry d.residual)
      (pointFilter ×ˢ 𝓝 v) (𝓝 (v-0)) := by
  refine Eventually.of_forall fun v => ?_
  rw [sub_zero,tendsto_pi_nhds]
  rintro ⟨i,j⟩
  let c := stop d.b.s j
  have hh := (d.ground.first_shot (δ := Prod.fst) (p := Prod.snd)
    (l := pointFilter ×ˢ 𝓝 v) (r := fun w => d.aim w.1 i j)
    tendsto_fst tendsto_snd (stop_mem d.b.s j) (d.ideal_rate i) (d.adjust_rate v i c)
    (by rw [adjust,sub_self]; exact (d.aim_first i j).comp tendsto_fst)).tendsto_at
      (left_mem_Icc.mpr zero_le_one)
  rw [d.adjust_zero] at hh
  exact hh

theorem matched :
    ∃ v : ℝ → Control, Tendsto v pointFilter (𝓝 0) ∧
      ∀ᶠ δ in pointFilter, ∀ i j, d.main δ (v δ) i (stop d.b.s j) = d.aim δ i j := by
  obtain ⟨v,hv,he⟩ := Cube.local_zero d.residual_cont d.residual_limit
  refine ⟨v,hv,?_⟩
  filter_upwards [he,self_mem_nhdsWithin] with δ hh hp i j
  have hd : 0 < δ := hp
  have hz : (d.shot δ (v δ) i 0 (stop d.b.s j) (d.aim δ i j) 0 - d.ideal i 0) /
      d.θ δ = 0 := congrFun hh (i,j)
  apply shot_agree ((d.drive δ (v δ) i 0).ok (d.h δ) hd (d.τ_pos hd))
    (left_mem_Icc.mpr zero_le_one) (stop_mem d.b.s j)
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp hz).resolve_right (d.θ_pos hd).ne')

end Construction

end
end SmalePugh.Proof.Scales
end

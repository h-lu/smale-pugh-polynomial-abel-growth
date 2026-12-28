module

public import SmalePugh.Proof.ScaleMoving
import Mathlib.Tactic.Linarith

/-!
# The two rescaled velocities at each marked time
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


theorem speed_formula (i : Bool) (δ t : ℝ) :
    a.signSpeed i δ t =
      -2*sgn i * (d.h δ*d.g.eval t+d.η δ*(d.B (a.v δ)).eval t) := by
  rw [signSpeed,pair,Construction.eqn,eval_mul,eval_C,d.drag_eval,d.η_eq]
  ring

theorem speed_limit (i : Bool) :
    LocalLimit pointFilter (a.signSpeed i) (fun _ => 0) := by
  intro t
  have he := (((d.h_small.comp tendsto_fst).mul
    ((d.g.continuous.tendsto t).comp (local_time t))).add
    ((d.η_small.comp tendsto_fst).mul (d.B_limit (a.limit.comp tendsto_fst)
      (local_time t)))).const_mul (-2*sgn i)
  simpa only [speed_formula,Function.comp_apply,zero_mul,add_zero,mul_zero] using he

theorem lead_small (d : Construction) (u : Tag) :
    LocalLimit pointFilter
      (fun δ v => d.g.eval (readAt (d.b.s.x u) δ v)/d.θ δ) (fun _ => 0) := by
  obtain ⟨P,hP⟩ := d.factor_site u
  intro v
  have hh : d.half < 2*d.m := by
    have := d.high; unfold Construction.order at *; omega
  have hs := ((pow_ratio (small_param v) hh).mul ((local_time v).pow (2*d.m))).mul
    ((P.continuous.tendsto _).comp (read_limit (δ := id) tendsto_id (d.b.s.x u) v))
  rw [zero_mul,zero_mul] at hs
  apply hs.congr
  intro z
  simp only [Function.comp_apply,hP,eval_mul,eval_pow,eval_sub,eval_X,eval_C,
    readAt,add_sub_cancel_left,mul_pow,id_eq,Construction.θ]
  ring

theorem active_speed (i : Bool) (u : Tag) :
    LocalLimit pointFilter
      (fun δ v => δ*a.signSpeed i δ (readAt (d.b.s.x u) δ v)/d.unitHeight δ)
      (fun _ => -2*sgn i*nodal u) := by
  intro v
  have hv := d.B_limit (a.limit.comp tendsto_fst)
    (read_limit (δ := id) tendsto_id (d.b.s.x u) v)
  rw [d.at_B] at hv
  have ht := ((lead_small d u v).add hv).const_mul (-2*sgn i)
  rw [zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [pos_param v] with z hz
  have hh := d.h_pos hz
  have hp := d.θ_pos hz
  simp only [Function.comp_apply,id_eq,speed_formula,d.height_eq,d.η_eq]
  field_simp

theorem inactive_speed (i : Bool) (u : Tag) :
    LocalLimit pointFilter
      (fun δ v => δ*a.signSpeed i δ (readAt (d.b.s.x u) δ v)/d.η δ)
      (fun _ => 0) := by
  intro v
  have ht := (small_param v).mul (a.active_speed i u v)
  rw [zero_mul] at ht
  refine ht.congr' ?_
  filter_upwards [pos_param v] with z hz
  rw [d.height_eq]
  have hh := d.η_pos hz
  field_simp

theorem unit_ratio (d : Construction) :
    Tendsto (fun δ => d.τ δ / d.unitHeight δ) pointFilter (𝓝 0) := by
  refine (tendsto_id.mono_right nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hd
  have hh := d.unit_pos (show 0 < δ from hd)
  rw [d.τ_eq,mul_div_cancel_left₀ _ hh.ne',id_eq]

theorem other_ratio (d : Construction) :
    Tendsto (fun δ => d.τ δ / d.η δ) pointFilter (𝓝 0) :=
  pow_ratio (tendsto_id.mono_right nhdsWithin_le_nhds)
    (show 3*d.half < d.order+1 by unfold Construction.order; omega)

end Chosen

end
end SmalePugh.Proof.Scales
end

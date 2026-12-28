module

public import SmalePugh.Proof.NegativeBase
import Mathlib.Tactic.Linarith

/-!
# Control of both squared paths at the positive sites
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Second
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Kinetics Generic Gaps Nodes Polynomial Real

namespace Matched
variable {g : Polynomial ℝ} {n q m : ℕ} {d : Design g n q m} (a : Matched d)

theorem P_up_local (j : Bool) : LocalLimit pointFilter
    (fun δ v => (a.P δ).eval (readAt (d.s.x (true,j)) δ v)/δ^(2*q+1))
    (d.Q (true,j)).eval := by
  simpa only [one_mul] using (a.up j).near

theorem squares_up (j : Bool) :
    LocalLimit pointFilter
      (fun δ => rescaled (squares (a.P δ)) (d.s.x (true,j)) δ (δ^(2*q+1)))
      (fun v => (d.Q (true,j)).eval v ^ 2) := by
  intro v
  simpa only [squares,rescaled,div_pow] using! (a.P_up_local j v).pow 2

theorem squares_up_far (j : Bool) (σ : ℝ) :
    Beyond (d.s.x (true,j)) (fun δ => δ^(2*q+2)) (numer g σ q)
      (fun δ => squares (a.P δ)) := by
  apply beyond_of_limit
  intro α u δ r ho
  obtain ⟨f,hf,he⟩ := (a.up j).far ho
  have hl := d.p.length
  have hb : ∀ᶠ i in (u : Filter α), bulk (2*q+1) q (δ i) (r i) ≤ sizeAt (2*q+1) q m (δ i) (r i) :=
    Eventually.of_forall fun i => bulk_le_size _ _ _ _ _
  refine ⟨_,_,sq_pos_of_pos hf,(outer_facts ho).mono fun _ h =>
    size_pos (2*q+1) m d.p.even h.1 h.2,floor_decay ho.small
      (outer_constant ho d.p.even d.qpos hb),?_,?_⟩
  · simpa only [squares,readAt,mul_one,div_pow] using! (local_at_one he).pow 2
  exact speed_small (F := fun t => -2*σ*g.eval t) (by fun_prop) ho d.p.even (by omega) hb

theorem U_up_far (j : Bool) :
    Beyond (d.s.x (true,j)) (fun δ => δ^(2*q+2)) (numer g (-1) q) a.U := by
  have hh := (a.Y_along (d.s.x (true,j))).eventually (lt_mem_nhds (d.b.ideal_pos j))
  filter_upwards [a.squares_up_far j (-1),hh.filter_mono inf_le_left,
    (pos_param (d.s.x (true,j))).filter_mono inf_le_left] with z hz hy hd
  have hle : squares (a.P z.1) z.2 ≤ a.U z.1 z.2 := by
    rw [a.U_eq,squares]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) hy.le)
  exact ⟨hz.1.trans_le hle,hz.2.trans (sqrt_le_sqrt hle)⟩

theorem U_up_local (j : Bool) :
    LocalLimit pointFilter (fun δ => rescaled (a.U δ) (d.s.x (true,j)) δ (δ^q))
      (fun _ => 2*d.b.ideal 0 (d.s.x (true,j))) := by
  let c := d.s.x (true,j)
  intro v
  have hz := pow_ratio (small_param v) (by omega : q < 2*q+1)
  have hy := (a.Y_along c).comp (at_site c v)
  have hh := (((a.P_up_local j v).mul hz).pow 2).add (hy.const_mul 2)
  rw [mul_zero,zero_pow (by decide : 2 ≠ 0),zero_add] at hh
  refine hh.congr' ?_
  filter_upwards [pos_param v] with z hd
  simp only [Function.comp_apply,rescaled,a.U_eq,c,div_mul_div_cancel₀ (pow_pos hd (2*q+1)).ne',
    pow_mul]
  field_simp
  ring

theorem up_clear (j : Bool) :
    Clear (d.s.x (true,j)) (fun δ => δ^(2*q+2)) a.U :=
  (a.U_up_far j).clear (W := fun δ => δ^q)
    (pow_ratio (tendsto_id.mono_right nhdsWithin_le_nhds) (by omega : q < 2*q+2))
    (a.U_up_local j) (fun _ => mul_pos (by norm_num) (d.b.ideal_pos j))
end Matched

end
end SmalePugh.Proof.Second
end

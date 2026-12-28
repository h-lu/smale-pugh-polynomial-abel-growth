module

public import SmalePugh.Proof.ScaledSiteSpeed
import Mathlib.Tactic.Linarith

/-!
# The height on the active trajectory and on the opposite trajectory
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


variable {α : Type} {l : Filter α} {δ r W : α → ℝ} {u : Tag} {b : ℝ} {f : ℝ → ℝ}

theorem quiet (i : Bool)
    (hδ : Tendsto δ l pointFilter) (hr : Tendsto r l (𝓝 0))
    (hw : ∀ᶠ j in l, 0 < W j) (ht : Tendsto (fun j => d.τ (δ j)/W j) l (𝓝 0))
    (hp : LocalLimit l (fun j v => (d.P (δ j)).eval (readAt (d.b.s.x u) (r j) v)/W j) f)
    (hs : Tendsto (fun j => a.start i u (δ j) (W j)) l (𝓝 b))
    (he : Tendsto (fun j => r j*d.η (δ j)/W j) l (𝓝 0))
    (hv : LocalLimit l (fun j v => r j*a.signSpeed i (δ j) (readAt (d.b.s.x u) (r j) v)/W j)
      (fun _ => 0)) :
    LocalLimit l (fun j => rescaled (a.U i (δ j)) (d.b.s.x u) (r j) (W j))
      (fun v => f v ^ 2 + b) := by
  apply (a.moving i u hδ hr hw ht).quiet (a.seed_limit i hδ hr hp hs)
  · simpa only [mul_zero,zero_mul] using a.kick_limit hδ hr hp he
  intro v
  simpa only [push_eq] using hv v

theorem profile (d : Construction) (u : Tag) :
    LocalLimit pointFilter (fun δ v =>
      (d.P δ).eval (readAt (d.b.s.x u) δ v)/d.unitHeight δ) (d.Q u).eval := by
  simpa only [one_mul,Construction.unitHeight] using (d.patch u).near

theorem active_height (i j : Bool) :
    LocalLimit pointFilter
      (fun δ => rescaled (a.U i δ) (d.b.s.x (i,j)) δ (d.unitHeight δ))
      (fun v => (d.Q (i,j)).eval v ^ 2) := by
  have h₀ : Tendsto id pointFilter (𝓝 (0:ℝ)) := tendsto_id.mono_right nhdsWithin_le_nhds
  have hw : ∀ᶠ δ in pointFilter, 0 < d.unitHeight δ :=
    (show ∀ᶠ δ in pointFilter, 0 < δ from self_mem_nhdsWithin).mono fun _ h => d.unit_pos h
  have hs : Tendsto (fun δ => a.start i (i,j) δ (d.unitHeight δ)) pointFilter (𝓝 0) :=
    tendsto_const_nhds.congr' ((a.active i j).mono fun δ he => by
      dsimp only; rw [start,he,mul_zero,zero_div])
  have he : Tendsto (fun δ => δ*d.η δ/d.unitHeight δ) pointFilter (𝓝 1) :=
    tendsto_const_nhds.congr' (hw.mono fun δ hp => by
      dsimp only; rw [mul_comm,← d.height_eq,div_self hp.ne'])
  apply (a.moving (δ := id) (r := id) i (i,j) tendsto_id h₀ hw (unit_ratio d)).active
    (β := motion (i,j)) (d.Q (i,j)).continuous (d.Qpos _)
  · simpa only [add_zero] using a.seed_limit (u := (i,j)) (W := d.unitHeight)
      i tendsto_id h₀ (profile _ _) hs
  · have hh := a.kick_limit (u := (i,j)) (W := d.unitHeight) tendsto_id h₀ (profile _ _) he
    intro t
    convert hh t using 2
    simp only [motion]; ring
  intro t
  simp only [id_eq,push_eq]
  exact a.active_speed _ _ t

theorem other_height (i j : Bool) :
    LocalLimit pointFilter (fun δ => rescaled (a.U i δ) (d.b.s.x (!i,j)) δ (d.η δ))
      (fun _ => 1) := by
  have h₀ : Tendsto id pointFilter (𝓝 (0:ℝ)) := tendsto_id.mono_right nhdsWithin_le_nhds
  have hw : ∀ᶠ δ in pointFilter, 0 < d.η δ :=
    (show ∀ᶠ δ in pointFilter, 0 < δ from self_mem_nhdsWithin).mono fun _ h => d.η_pos h
  have hs : Tendsto (fun δ => a.start i (!i,j) δ (d.η δ)) pointFilter (𝓝 1) :=
    tendsto_const_nhds.congr' (((a.inactive i j).and hw).mono fun δ he => by
      dsimp only; rw [start,he.1,div_self (sq_pos_of_pos he.2).ne'])
  have he : Tendsto (fun δ => δ*d.η δ/d.η δ) pointFilter (𝓝 0) :=
    h₀.congr' (hw.mono fun δ hp => by dsimp only; rw [mul_div_cancel_right₀ _ hp.ne',id_eq])
  have hp : LocalLimit pointFilter (fun δ v =>
      (d.P δ).eval (readAt (d.b.s.x (!i,j)) δ v)/d.η δ) (fun _ => 0) := by
    intro v
    have hh := (profile d (!i,j) v).mul (small_param v)
    rw [mul_zero] at hh
    refine hh.congr' ?_
    filter_upwards [pos_param v] with z hz
    have hn := d.η_pos hz
    rw [d.height_eq]
    field_simp
  simpa only [zero_pow (show 2 ≠ 0 by decide),zero_add,id_eq] using
    a.quiet (δ := id) (W := d.η) (u := (!i,j)) i tendsto_id h₀ hw
      (other_ratio d) hp hs he (a.inactive_speed i (!i,j))

end Chosen

end
end SmalePugh.Proof.Scales
end

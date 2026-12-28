module

public import SmalePugh.Proof.ChosenScales
import Mathlib.Tactic.Linarith

/-!
# A common local equation for the active, inactive and outer time scales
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


variable {α : Type} {l : Filter α} {δ r W : α → ℝ} {u : Tag} {j b : ℝ} {f : ℝ → ℝ}

def start (i : Bool) (u : Tag) (δ W : ℝ) :=
  2*d.h δ*a.Y i δ (d.b.s.x u)/W^2

def seed (i : Bool) (u : Tag) (δ r W v : ℝ) :=
  rescaled ((a.sys i δ).U (d.h δ) (fun _ => a.Y i δ (d.b.s.x u)))
    (d.b.s.x u) r W v

def kick (u : Tag) (δ r W v : ℝ) :=
  r*(2*d.h δ/W^2)*(d.forcing δ (a.v δ)).eval (readAt (d.b.s.x u) r v)

def push (i : Bool) (u : Tag) (δ r W v : ℝ) :=
  r*(2*d.h δ/W)*(a.sys i δ).B.eval (readAt (d.b.s.x u) r v)

theorem moving (i : Bool) (u : Tag)
    (hδ : Tendsto δ l pointFilter) (hr : Tendsto r l (𝓝 0))
    (hw : ∀ᶠ j in l, 0 < W j) (ht : Tendsto (fun j => d.τ (δ j)/W j) l (𝓝 0)) :
    Moving l (fun j => d.τ (δ j)/W j)
      (fun j => rescaled (a.U i (δ j)) (d.b.s.x u) (r j) (W j))
      (fun j => a.seed i u (δ j) (r j) (W j)) (fun j => a.kick u (δ j) (r j) (W j))
      (fun j => a.push i u (δ j) (r j) (W j)) := by
  have hm := moving_of_correction (D := fun j => a.sys i (δ j))
    (Y := fun j => a.Y i (δ j)) (h := fun j => d.h (δ j)) (τ := fun j => d.τ (δ j))
    (d.b.s.inside u) hr hw ht (hδ.eventually (a.actual i))
    (f := fun j _ => a.Y i (δ j) (d.b.s.x u)) (f' := fun _ _ => 0)
    (Eventually.of_forall fun _ => rfl) (fun _ _ => hasDerivAt_const _ _)
    (u := fun _ _ => 0) (u' := fun _ _ => 0)
    (fun _ => rfl) (fun _ _ => hasDerivAt_const _ _)
  unfold U seed kick push
  simpa only [sub_zero,add_zero,sys,Construction.drive] using hm

theorem push_eq (i : Bool) (u : Tag) (δ r W v : ℝ) :
    a.push i u δ r W v = r*a.signSpeed i δ (readAt (d.b.s.x u) r v)/W := by
  simp only [push,signSpeed,sys,Construction.drive,pair,Construction.eqn,eval_mul,eval_C]
  ring

theorem seed_eq (i : Bool) (u : Tag) (δ r W v : ℝ) :
    a.seed i u δ r W v =
      ((d.P δ).eval (readAt (d.b.s.x u) r v)/W)^2 *
        (1+2*d.θ δ*d.sm.T.eval (readAt (d.b.s.x u) r v)) + a.start i u δ W := by
  rw [seed,rescaled,Drive.U,sys,d.drive_eval,zero_add,d.F_eval,start,div_pow,add_div]
  ring

theorem kick_eq (u : Tag) (δ r W v : ℝ) :
    a.kick u δ r W v = 2*(r*d.η δ/W) *
      ((d.P δ).eval (readAt (d.b.s.x u) r v)/W) *
      (d.A (a.v δ)).eval (readAt (d.b.s.x u) r v) := by
  rw [kick,d.force_eval,d.η_eq]
  ring

theorem read_to (hr : Tendsto r l (𝓝 0)) (c v : ℝ) :
    Tendsto (fun z : α × ℝ => readAt c (r z.1) z.2) (l ×ˢ 𝓝 v) (𝓝 c) := by
  simpa only [readAt,Function.comp_apply,zero_mul,add_zero] using!
    (((hr.comp tendsto_fst).mul (tendsto_snd (g := 𝓝 v))).const_add c)

theorem seed_limit (i : Bool) (hδ : Tendsto δ l pointFilter) (hr : Tendsto r l (𝓝 0))
    (hp : LocalLimit l (fun j v => (d.P (δ j)).eval (readAt (d.b.s.x u) (r j) v)/W j) f)
    (hs : Tendsto (fun j => a.start i u (δ j) (W j)) l (𝓝 b)) :
    LocalLimit l (fun j => a.seed i u (δ j) (r j) (W j)) (fun v => f v ^ 2 + b) := by
  intro v
  have he := ((((d.θ_small.comp hδ).comp tendsto_fst).const_mul 2).mul
    ((d.sm.T.continuous.tendsto _).comp (read_to hr (d.b.s.x u) v))).const_add 1
  have ht := (((hp v).pow 2).mul he).add (hs.comp tendsto_fst)
  simpa only [seed_eq,Function.comp_apply,mul_zero,zero_mul,add_zero,mul_one] using ht

theorem kick_limit (hδ : Tendsto δ l pointFilter) (hr : Tendsto r l (𝓝 0))
    (hp : LocalLimit l (fun j v => (d.P (δ j)).eval (readAt (d.b.s.x u) (r j) v)/W j) f)
    (hs : Tendsto (fun j => r j*d.η (δ j)/W j) l (𝓝 b)) :
    LocalLimit l (fun j => a.kick u (δ j) (r j) (W j))
      (fun v => 2*b*f v*(sgn u.1*nodal u)) := by
  intro v
  have hu := d.A_limit ((a.limit.comp hδ).comp tendsto_fst) (read_to hr (d.b.s.x u) v)
  rw [d.at_A] at hu
  simp only [kick_eq]
  exact (((hs.comp tendsto_fst).const_mul 2).mul (hp v)).mul hu

end Chosen

end
end SmalePugh.Proof.Scales
end

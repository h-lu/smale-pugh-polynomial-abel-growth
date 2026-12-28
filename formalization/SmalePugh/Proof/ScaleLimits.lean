module

public import SmalePugh.Proof.ScaleDrive
import Mathlib.Tactic.Linarith

/-!
# The coefficient limit of the Abel pair and its first perturbation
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


variable {α : Type} {l : Filter α} {δ x : α → ℝ} {t : ℝ} {p : α → Control} {v : Control}

theorem F_limit (hδ : Tendsto δ l pointFilter) (hx : Tendsto x l (𝓝 t)) :
    Tendsto (fun a => (d.F (δ a)).eval (x a)) l (𝓝 (d.b.H.eval t ^ 2)) := by
  have hv := ((d.P_limit (hδ.mono_right nhdsWithin_le_nhds) hx).pow 2).mul
    ((((d.θ_small.comp hδ).const_mul 2).mul ((d.sm.T.continuous.tendsto _).comp hx)).const_add 1)
  simpa only [F_eval,mul_zero,zero_mul,add_zero,mul_one,Function.comp_apply] using hv

theorem F_first (hδ : Tendsto δ l pointFilter) (hx : Tendsto x l (𝓝 t)) :
    Tendsto (fun a => ((d.F (δ a)).eval (x a) - d.b.H.eval (x a) ^ 2)/d.θ (δ a)) l
      (𝓝 (2*d.b.H.eval t ^ 2*d.sm.T.eval t)) := by
  have hp := d.P_limit (hδ.mono_right nhdsWithin_le_nhds) hx
  have hh := ((d.P_first hδ hx).mul (hp.add ((d.b.H.continuous.tendsto t).comp hx))).add
    (((hp.pow 2).const_mul 2).mul ((d.sm.T.continuous.tendsto t).comp hx))
  rw [zero_mul,zero_add] at hh
  refine hh.congr' ?_
  filter_upwards [hδ.eventually self_mem_nhdsWithin] with a ha
  have hf := d.θ_pos (show 0 < δ a from ha)
  simp only [Function.comp_apply,F_eval]
  field_simp
  ring

theorem drag_limit (hδ : Tendsto δ l pointFilter) (hp : Tendsto p l (𝓝 v))
    (hx : Tendsto x l (𝓝 t)) :
    Tendsto (fun a => (d.drag (δ a) (p a)).eval (x a)) l (𝓝 (d.g.eval t)) := by
  have hh := ((d.g.continuous.tendsto t).comp hx).add
    ((d.θ_small.comp hδ).mul (d.B_limit hp hx))
  simpa only [drag_eval,zero_mul,add_zero,Function.comp_apply] using hh

theorem force_limit (hδ : Tendsto δ l pointFilter) (hp : Tendsto p l (𝓝 v))
    (hx : Tendsto x l (𝓝 t)) :
    Tendsto (fun a => (d.forcing (δ a) (p a)).eval (x a)) l (𝓝 0) := by
  have hh := ((d.θ_small.comp hδ).mul (d.P_limit (hδ.mono_right nhdsWithin_le_nhds) hx)).mul
    (d.A_limit hp hx)
  simpa only [force_eval,zero_mul,Function.comp_apply] using hh

theorem degree_background : DegreeLE (background d.b.H) d.deg := by
  have hd := background_degree d.b.degree
  have ht : 2 * width d.m ≤ d.deg := by
    have := d.b.hm
    unfold deg width
    omega
  exact ⟨hd.1.trans ht,hd.2.trans ht⟩

theorem scale_limit (hδ : Tendsto δ l pointFilter) (hp : Tendsto p l (𝓝 v)) :
    Tendsto (fun a => scale (d.eqn (δ a) (p a))) l (𝓝 (scale (background d.b.H))) := by
  have hF : PolyLimit l (fun i => d.F (δ i)) (d.b.H^2) d.deg := by
    refine ⟨?_,Eventually.of_forall fun _ => d.F_degree _,fun t => ?_⟩
    · rw [natDegree_pow]
      have := d.b.hm
      have hd := d.b.degree
      unfold deg width at *
      omega
    rw [eval_pow]
    exact d.F_limit hδ tendsto_const_nhds
  have hA : PolyLimit l (fun i => d.forcing (δ i) (p i)) 0 d.deg := by
    refine ⟨by simp,Eventually.of_forall fun _ => d.force_degree _ _,fun t => ?_⟩
    rw [eval_zero]
    exact d.force_limit hδ hp tendsto_const_nhds
  have hB : PolyLimit l (fun i => d.drag (δ i) (p i)) d.g d.deg := by
    refine ⟨?_,Eventually.of_forall fun _ => d.drag_degree _ _,fun t =>
      d.drag_limit hδ hp tendsto_const_nhds⟩
    refine (lead_deg d.b.degree d.k).trans ?_
    have := d.b.hm
    unfold deg width
    rw [Nat.add_mul]
    omega
  apply Generic.scale_limit d.degree_background (Eventually.of_forall fun _ => d.degree _ _)
  · intro j
    have hh := ((hF.derivative.coeff j).const_mul (-1/2)).sub ((d.h_small.comp hδ).mul (hA.coeff j))
    simpa only [eqn,coeff_sub,coeff_C_mul,background,Function.comp_apply,zero_mul,sub_zero] using hh
  intro j
  have hh := (d.h_small.comp hδ).mul (hB.coeff j)
  simpa only [eqn,coeff_C_mul,background,Function.comp_apply,zero_mul,Polynomial.coeff_zero] using hh

end Construction

end
end SmalePugh.Proof.Scales
end

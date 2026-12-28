module

public import SmalePugh.Proof.LengthDivision
import Mathlib.Tactic.Linarith

/-!
# Two transverse parameters after removal of the length
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Cub
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Polynomial

open scoped ContDiff
theorem smooth_beta : ContDiff ℝ ω Chart.beta := by unfold Chart.beta; fun_prop

def byAlpha (y : Chart × ℝ) := cut (y.1,y.2,y.1.beta)
def byBeta (y : Chart × ℝ) := cut (y.1,0,y.2)

theorem alpha_family (p : Chart × ℝ) : HolomorphicFamily byAlpha p 0 :=
  (cut_family _).comp (q := p) (u := fun y => (y.1,y.2,y.1.beta))
    (by apply ContDiffAt.analyticAt; unfold Chart.beta; fun_prop)

theorem beta_family (p : Chart × ℝ) : HolomorphicFamily byBeta p 0 :=
  (cut_family _).comp (q := p) (u := fun y => (y.1,(0:ℝ),y.2))
    (by apply ContDiffAt.analyticAt; fun_prop)

theorem I₁_eq : I₁ = fun x => paramDiff byAlpha (x,x 6) := by
  funext x z
  rw [paramDiff_value]
  rfl

theorem I₁_family (x : Chart) : HolomorphicFamily I₁ x 0 := by
  rw [I₁_eq]
  exact (holomorphic_paramDiff (alpha_family _) (alpha_family _)).comp
    (q := x) (u := fun y => (y,y 6)) (by apply ContDiffAt.analyticAt; fun_prop)

theorem I₂_family (x : Chart) : HolomorphicFamily I₂ x 0 :=
  (holomorphic_paramDivide (beta_family (x,x.beta)) (beta_family (x,0)) (cut_zero x)).comp
    (q := x) (u := fun y => (y,y.beta)) (analyticAt_id.prod smooth_beta.contDiffAt.analyticAt)

theorem transverse (x : Chart) :
    ∀ᶠ y : Chart × ℂ in 𝓝 (x,0), I (slice y.1 (y.1 2) (y.1 6) y.1.beta).data y.2 =
      (y.1 2 : ℂ) * (y.1 6 * I₁ y.1 y.2 + y.1.beta * I₂ y.1 y.2) := by
  have hh : Continuous (fun y : Chart × ℂ => ((y.1,y.1 6,y.1.beta),y.2)) := by
    unfold Chart.beta; fun_prop
  filter_upwards [cut_zero x,(hh.tendsto (x,0)).eventually (cut_spec _)] with ⟨u,w⟩ h₀ hh'
  have h₁ : (u 6:ℂ)*I₁ u w = cut (u,u 6,u.beta) w - cut (u,0,u.beta) w := by
    rw [I₁_eq]
    exact paramDiff_spec byAlpha u (u 6) w
  have h₂ : (u.beta:ℂ)*I₂ u w = cut (u,0,u.beta) w :=
    paramDivide_spec (f := byBeta) (p := u) (z := w) h₀ u.beta
  dsimp only
  rw [h₁,h₂,sub_add_cancel]
  exact hh'.symm

theorem transverse_I (x : Chart) (hx : x 0^2+x 1^2 = 1)
    (hα : x 6 = 0) (ha : x 7 = 0) (hb : x 8 = 0) :
    I x.data =ᶠ[𝓝 0] fun z => (x 2:ℂ)*x.beta*I₂ x z := by
  filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (transverse x)] with w hw
  dsimp only [id] at hw
  rwa [slice_recover x hx ha hb,hα,Complex.ofReal_zero,zero_mul,zero_add,← mul_assoc] at hw

end
end SmalePugh.Proof.Cub
end

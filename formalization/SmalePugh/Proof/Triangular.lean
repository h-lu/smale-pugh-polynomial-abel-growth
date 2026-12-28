module

public import SmalePugh.Proof.OcticShape
import Mathlib.Tactic.Linarith

/-!
# Polynomial inverse to the triangular system and nonsingularity of its differential
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Weight
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Cub Inverse Polynomial
open scoped ContDiff


variable {q σ : ℝ}

theorem read_unscale (hq : q ≠ 0) (hσ : σ ∈ signs) (t : Weights) :
    read q σ (unscale q σ t) = t := by
  have he := E_ne hq hσ
  have hn := N_ne hq
  rw [read_formula]
  funext i
  fin_cases i <;> simp [unscale,lead] <;> field_simp <;> ring

theorem unscale_read (hq : q ≠ 0) (hσ : σ ∈ signs) (v : Weights) :
    unscale q σ (read q σ v) = v := by
  have he := E_ne hq hσ
  have hn := N_ne hq
  rw [read_formula]
  funext i
  fin_cases i <;> simp [unscale,lead] <;> field_simp <;> ring

theorem smooth_unscale (q σ : ℝ) : ContDiff ℝ ω (unscale q σ) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [unscale] <;> fun_prop

theorem smooth_read (q σ : ℝ) : ContDiff ℝ ω (read q σ) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [read_formula] <;> fun_prop

theorem differential_inverse {g h : Weights → Weights} {v : Weights}
    (hg : DifferentiableAt ℝ g v) (hh : DifferentiableAt ℝ h (g v))
    (he : h ∘ g =ᶠ[𝓝 v] id) : Function.Bijective (fderiv ℝ g v) := by
  have h₁ := (hh.hasFDerivAt.comp v hg.hasFDerivAt).congr_of_eventuallyEq he.symm
  have eq := h₁.unique (hasFDerivAt_id (𝕜 := ℝ) v)
  have hi : Function.Injective (fderiv ℝ g v) := by
    apply Function.LeftInverse.injective (g := fderiv ℝ h (g v))
    intro x
    exact DFunLike.congr_fun eq x
  exact ⟨hi,LinearMap.surjective_of_injective (f := (fderiv ℝ g v).toLinearMap) hi⟩

theorem read_regular (hq : q ≠ 0) (hσ : σ ∈ signs) (v : Weights) :
    Function.Bijective (fderiv ℝ (read q σ) v) :=
  differential_inverse ((smooth_read q σ).differentiable (by decide) v)
    ((smooth_unscale q σ).differentiable (by decide) _) (Eventually.of_forall (unscale_read hq hσ))

theorem recover_octic (hq : q ≠ 0) (hσ : σ ∈ signs) {p : Polynomial ℝ}
    (hp : p.natDegree = 8) (hp' : p.Monic) (hr : Relation p) :
    monic q σ (unscale q σ (independent p)) = p := by
  obtain ⟨hd,hm,hr'⟩ := octic_shape hq hσ (unscale q σ (independent p))
  exact rel_ext hd hm hr' hp hp' hr (read_unscale hq hσ _)

theorem triangular : Triangular := by
  intro q hq σ hσ
  constructor
  · intro v
    obtain ⟨hd,hm,hr⟩ := octic_shape hq hσ v
    exact ⟨hd,hm,hr,read_regular hq hσ v⟩
  intro p hp hp' hr
  refine ⟨_,recover_octic hq hσ hp hp' hr,?_⟩
  intro w hw
  rw [← hw]
  exact (unscale_read hq hσ w).symm

end
end SmalePugh.Proof.Weight
end

module

public import SmalePugh.Proof.SeventhVariation
import Mathlib.Tactic.Linarith

/-!
# Invertibility of the seven jet equations by a local right inverse
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Weight
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Cub Inverse Polynomial
open scoped ContDiff


theorem scalar_regular {f : ℝ → ℝ} {x c : ℝ} (hf : HasDerivAt f c x) (hc : c ≠ 0) :
    Function.Bijective (fderiv ℝ f x) := by
  have hi : Function.Injective (fderiv ℝ f x) := by
    rw [hf.hasFDerivAt.fderiv]
    intro a b he
    apply mul_right_cancel₀ hc
    simpa using he
  exact ⟨hi,LinearMap.surjective_of_injective (f := (fderiv ℝ f x).toLinearMap) hi⟩

theorem model_monic {t : ℝ} (ht : spreadPoly t = 0) : monic 1 1 (model_v t) = model7 t := by
  have h := vary_shape (0,t)
  rw [vary_zero] at h
  exact recover_octic one_ne_zero one_sign h.1 h.2
    ((defect_zero _).mp (by rw [model_defect,ht,mul_zero]))

theorem lower_reading {u : Weights × ℝ} (h : defect (vary u) = 0) :
    sevenTaylor (unscale 1 1 (independent (vary u))) = u.1 := by
  have he := recover_octic one_ne_zero one_sign (vary_shape u).1 (vary_shape u).2
    ((defect_zero _).mp h)
  funext i
  simpa only [sevenTaylor,he,taylor_apply,map_one] using vary_low u i

theorem model_zeros {t : ℝ} (ht : spreadPoly t = 0) : sevenTaylor (model_v t) = 0 := by
  have h := lower_reading (u := (0,t)) (by rw [vary_zero,model_defect,ht,mul_zero])
  rw [vary_zero] at h
  exact h

theorem solve_defect {t : ℝ} (ht : t ∈ Ioo (3:ℝ) 4) (he : spreadPoly t = 0) :
    ∃ g : Weights → ℝ, ContDiffAt ℝ ω g 0 ∧ g 0 = t ∧
      ∀ᶠ y in 𝓝 (0:Weights), defect (vary (y,g y)) = 0 := by
  have hf : Function.Bijective (fderiv ℝ (fun z => defect (vary (0,z))) t) := by
    simp only [vary_zero,model_defect]
    apply scalar_regular ((spread_deriv t).const_mul _)
    have hn := spread_simple ht
    rw [(spread_deriv t).deriv] at hn
    exact mul_ne_zero (by norm_num) hn
  obtain ⟨g,hg,hg',hg''⟩ := implicit_section (f := fun y => defect (vary y))
    (p := (0:Weights)) (x := t) defect_smooth.contDiffAt (by decide) hf
  rw [vary_zero,model_defect,he,mul_zero] at hg''
  exact ⟨g,hg,hg',hg''⟩

theorem model_regular {t : ℝ} (ht : t ∈ Ioo (3:ℝ) 4) (he : spreadPoly t = 0) :
    Function.Bijective (fderiv ℝ sevenTaylor (model_v t)) := by
  obtain ⟨g,hg,hg',hh⟩ := solve_defect ht he
  let h (y : Weights) := unscale 1 1 (independent (vary (y,g y)))
  have h₀ : h 0 = model_v t := by simp only [h,hg',vary_zero,model_v]
  have h₁ : ContDiffAt ℝ ω h 0 :=
    (smooth_unscale 1 1).comp_contDiffAt _
      (vary_free.comp_contDiffAt _ (contDiffAt_id.prodMk hg))
  have h₂ : sevenTaylor ∘ h =ᶠ[𝓝 0] id := hh.mono fun _ hy => lower_reading hy
  have h₃ := (((smooth_seven.differentiable (by decide)) (h 0)).hasFDerivAt.comp 0
    (h₁.differentiableAt (by decide)).hasFDerivAt).congr_of_eventuallyEq h₂.symm
  have eq := h₃.unique (hasFDerivAt_id (𝕜 := ℝ) 0)
  rw [h₀] at eq
  have hs : Function.Surjective (fderiv ℝ sevenTaylor (model_v t)) :=
    fun y => ⟨fderiv ℝ h 0 y,DFunLike.congr_fun eq y⟩
  exact ⟨(LinearMap.injective_iff_surjective
    (f := (fderiv ℝ sevenTaylor (model_v t)).toLinearMap)).mpr hs,hs⟩

theorem sevenJacobian : SevenJacobian :=
  fun _ ht he => ⟨spread_simple ht,_,model_monic he,model_gamma he,gamma_ne he,
    model_zeros he,model_regular ht he⟩

end
end SmalePugh.Proof.Weight
end

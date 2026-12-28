module

public import SmalePugh.Proof.ExtremeDirection
import Mathlib.Tactic.Linarith

/-!
# Transfer of the limiting divided inverse to the forward displacement
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Cub
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Polynomial

open Inverse HolomorphicFamily

def slopeUnit (y : Bundle) (z : ℂ) := 1 + z * DC y.1.data z
def forward (y : Bundle) : ℂ → ℂ := ret y.1.data (-1)
def restored (y : Bundle) (z : ℂ) := -(slopeUnit y z)^2 * mix y (forward y z)

theorem forward_zero (y : Bundle) : forward y 0 = 0 := ret_zero _ _

theorem slope_family (y : Bundle) : HolomorphicFamily slopeUnit y 0 := by
  have ha : HolomorphicFamily (fun v : Bundle => DC v.1.data) y 0 := by
    simp only [chart_data]
    exact (direct_family _).comp (q := y) (u := fun v => columns v.1)
      (smooth_columns.contDiffAt.analyticAt.comp analyticAt_fst)
  exact (num y 1 0).add ((state y 0).mul ha)

theorem forward_family (y : Bundle) : HolomorphicFamily forward y 0 := by
  apply ((state y 0).mul (slope_family y)).congr
  exact Eventually.of_forall fun v => (ret_linear v.1.1.data v.2).symm

theorem restored_family (y : Bundle) : HolomorphicFamily restored y 0 := by
  have hf : HolomorphicFamily mix y (forward y 0) := by rw [forward_zero]; exact mix_family _
  exact ((slope_family y).pow 2).neg.mul (hf.subst (forward_family y))

theorem restored_order (y : Bundle) : analyticOrderAt (mix y) 0 = analyticOrderAt (restored y) 0 := by
  have hn : deriv (forward y) 0 ≠ 0 := by
    rw [forward,(ret_derivative (zero_mem _ _)).deriv,← Complex.exp_eq_exp_ℂ]
    exact Complex.exp_ne_zero _
  have hf := (forward_family y).slice
  have hc : AnalyticAt ℂ (mix y) (forward y 0) := by rw [forward_zero]; exact (mix_family y).slice
  have hu : AnalyticAt ℂ (fun z => -(slopeUnit y z)^2) 0 := ((slope_family y).slice.pow 2).neg
  have hz : -(slopeUnit y 0)^2 ≠ 0 := by simp [slopeUnit]
  change _ = analyticOrderAt ((fun z => -(slopeUnit y z)^2) * (mix y ∘ forward y)) 0
  rw [analyticOrderAt_mul hu (hc.comp hf),hu.analyticOrderAt_eq_zero.mpr hz,zero_add,
    analyticOrderAt_comp_of_deriv_ne_zero hf hn,forward_zero]

theorem restored_spec (x : Chart) :
    ∀ᶠ y : Chart × ℂ in 𝓝 (x,0), y.1.valid →
      DC y.1.data y.2 = (y.1.delta:ℂ)*restored (y.1,ray y.1) y.2 := by
  have hd : ∀ᶠ y : Chart × ℂ in 𝓝 (x,0), y.2 ∈ domain y.1.data (-1) := by
    simp only [chart_data]
    exact (((smooth_columns.continuous.comp continuous_fst).prodMk continuous_snd).tendsto
      (x,(0:ℂ))).eventually (joint_direct (v := (columns x,0)) (zero_mem _ _)).2
  have ht : ContinuousAt (fun y : Chart × ℂ => (y.1,ret y.1.data (-1) y.2)) (x,0) := by
    have hm : Continuous (fun y : Chart × ℂ => ((y.1,(0:Direction)),y.2)) := by fun_prop
    exact continuousAt_fst.prodMk ((forward_family (x,0)).joint.continuousAt.comp
      (x := (x,0)) (f := fun y => ((y.1,0),y.2)) hm.continuousAt)
  have he := ht.tendsto
  simp only [ret_zero] at he
  filter_upwards [hd,he.eventually (mix_spec x)] with ⟨v,z⟩ h hem hv
  have h₁ := hem hv
  change I v.data (ret v.data (-1) z) = (v.delta:ℂ) * mix (v,ray v) (forward (v,ray v) z) at h₁
  have h₂ : (slopeUnit (v,ray v) z)⁻¹ = unit v.data z := (unit_formula _ _).symm
  have h₃ : slopeUnit (v,ray v) z ≠ 0 := by
    intro hn
    rw [hn,inv_zero] at h₂
    exact unit_ne h h₂.symm
  rw [inverse_unit h,← h₂] at h₁
  dsimp only [restored]
  rw [← mul_assoc,mul_right_comm,← h₁]
  field_simp

end
end SmalePugh.Proof.Cub
end

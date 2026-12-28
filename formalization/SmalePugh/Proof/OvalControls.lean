module

public import SmalePugh.Proof.OvalLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Uniform convergence of the two angular factors

Use e = η². Factoring k as (η+sin² t)(1-D h) separates the possibly
vanishing first factor from the one in which the unknown path occurs.
The second perturbation is uniformly at most η.
-/

set_option autoImplicit false
noncomputable section
open Set Real Filter Topology
namespace SmalePugh.Proof.Oval
open Arc
@[expose] public section

abbrev Control := ℝ × ℝ × Path × Path

def sine : Path := ⟨fun t => sin t, by fun_prop⟩
def cosine : Path := ⟨fun t => cos t, by fun_prop⟩

def taper : C(ℝ, Path) :=
  (⟨fun v : ℝ × Segment => √(v.1 + sin v.2 ^ 2), by fun_prop⟩ : C(ℝ × Segment, ℝ)).curry

@[simp] theorem taper_apply (η : ℝ) (t : Segment) :
    taper η t = √(η + sin t ^ 2) := rfl

def ratio (η : ℝ) : Path :=
  if h : 0 < η then
    ⟨fun t => η^2 * cos t^2 / (η + sin t^2),
      Continuous.div (by fun_prop) (by fun_prop) (by intro; positivity)⟩
  else 0

theorem ratio_pos {η : ℝ} (h : 0 < η) (t : Segment) :
    ratio η t = η^2 * cos t^2 / (η + sin t^2) := by rw [ratio,dite_eq_left h]; rfl

@[simp] theorem ratio_zero : ratio 0 = 0 := by simp [ratio]

theorem ratio_bound (η : ℝ) : ‖ratio η‖ ≤ |η| := by
  by_cases h : 0 < η
  · apply (ContinuousMap.norm_le _ (abs_nonneg _)).mpr
    intro t
    rw [ratio_pos h,Real.norm_eq_abs,abs_of_nonneg (by positivity),abs_of_pos h]
    apply (div_le_iff₀ (by positivity)).mpr
    have ht : cos t ^ 2 ≤ 1 := by linarith [sin_sq_add_cos_sq t,sq_nonneg (sin t)]
    calc
      _ ≤ η^2 * 1 := mul_le_mul_of_nonneg_left ht (sq_nonneg η)
      _ ≤ _ := by nlinarith [mul_nonneg h.le (sq_nonneg (sin t))]
  · simp [ratio,h]

theorem ratio_limit : Tendsto ratio (𝓝 0) (𝓝 0) :=
  squeeze_zero_norm ratio_bound (by simpa using (continuous_abs.tendsto (0:ℝ)))

def control (δ η : ℝ) : Control := (δ,η^2,taper η,ratio η)
def seed (δ : ℝ) : Control := (δ,0,taper 0,0)

theorem control_limit (δ : ℝ) : Tendsto (control δ) (𝓝 0) (𝓝 (seed δ)) :=
  tendsto_const_nhds.prodMk_nhds ((show Tendsto (fun x : ℝ => x^2) (𝓝 0) (𝓝 0) by
    simpa using (show Continuous (fun x : ℝ => x^2) by fun_prop).tendsto 0).prodMk_nhds
      ((taper.continuous.tendsto _).prodMk_nhds ratio_limit))

theorem k_factor {η h : ℝ} (hη : 0 < η) (t : Segment) (hs : 0 < 1+η^2*h) :
    k η (X (η^2) t h) = (η + sin t^2) * (1 - ratio η t * h) := by
  rw [k,X,mul_pow,neg_sq,radius_sq hs,ratio_pos hη]
  have hn : 0 < η + sin t ^ 2 := by positivity
  rw [mul_sub,mul_one,← mul_assoc,mul_div_cancel₀ _ hn.ne']
  linear_combination -(sin_sq_add_cos_sq t)

theorem actual_factor {η h : ℝ} (hη : 0 < η) (t : Segment) (hs : 0 < 1+η^2*h)
    (hr : 0 < 1-ratio η t*h) :
    0 < k η (X (η^2) t h) ∧ A η (η^2) t h = taper η t * √(1-ratio η t*h) := by
  rw [A,k_factor hη t hs,taper_apply,sqrt_mul (by positivity)]
  exact ⟨by positivity,rfl⟩

end
end SmalePugh.Proof.Oval
end

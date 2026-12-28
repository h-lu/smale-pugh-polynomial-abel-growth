module

public import SmalePugh.Proof.QuarticTransfer
import Mathlib.Tactic.Linarith

/-!
# The four cancellations for the limiting quartic
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Radical
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Polynomial Cub

theorem intL_congr {f g : ℝ → ℝ} (he : EqOn f g (Icc (-1:ℝ) 1)) : intL f = intL g := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  intro t ht
  exact congrArg (L.derivative.eval t * ·) (he ht)

theorem intL_scale (f : ℝ → ℝ) (c : ℝ) :
    intL (fun t => c * f t) = c * intL f := by
  rw [intL,intL,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp
  ring

theorem quartic_moment (j : ℕ) : intL (fun t => W.eval t ^ j) = (-4)^j * m j 1 (1/7) 0 := by
  rw [m,← intL_scale]
  apply intL_congr
  intro t _
  simp only [← mul_pow]
  simp [W_formula,primitive,Qstar]

theorem quartic_low (j : ℕ) (hj : j ≤ 3) : intL (fun t => W.eval t ^ j) = 0 := by
  rw [quartic_moment]
  interval_cases j
  · simp [m,intL,integral_derivative,ml_end.1,ml_end.2]
  · rw [moment_m1,mul_zero]
  · rw [d_moment,mul_zero,mul_zero]
  · rw [m3_zero]; norm_num

theorem quartic_four : intL (fun t => W.eval t ^ 4) = -33554432/101846745 := by
  rw [quartic_moment,m,moment_r4]
  norm_num

def Killed (f : ℝ → ℝ) := Continuous f ∧ intL f = 0

namespace Killed
variable {f g : ℝ → ℝ}

theorem add (hf : Killed f) (hg : Killed g) : Killed (fun t => f t + g t) := by
  refine ⟨hf.1.add hg.1,?_⟩
  have h₁ : Continuous (fun t => L.derivative.eval t * f t) := L.derivative.continuous.mul hf.1
  have h₂ : Continuous (fun t => L.derivative.eval t * g t) := L.derivative.continuous.mul hg.1
  simp only [intL,mul_add,intervalIntegral.integral_add (h₁.intervalIntegrable _ _)
    (h₂.intervalIntegrable _ _)]
  exact (congrArg₂ (·+·) hf.2 hg.2).trans (zero_add _)

theorem scale (hf : Killed f) (c : ℝ) : Killed (fun t => c * f t) :=
  ⟨continuous_const.mul hf.1,by rw [intL_scale,hf.2,mul_zero]⟩

theorem power (j : ℕ) (hj : j ≤ 3) : Killed (fun t => W.eval t ^ j) :=
  ⟨by fun_prop,quartic_low j hj⟩

theorem cubic (a b c d : ℝ) :
    Killed (fun t => a + b*W.eval t + c*W.eval t^2 + d*W.eval t^3) := by
  simpa only [pow_zero,pow_one,mul_one] using ((((power 0 (by decide)).scale a).add
    ((power 1 (by decide)).scale b)).add ((power 2 (by decide)).scale c)).add
      ((power 3 (by decide)).scale d)

end Killed

end
end SmalePugh.Proof.Radical
end

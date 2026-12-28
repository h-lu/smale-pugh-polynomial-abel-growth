module

public import SmalePugh.Proof.ChartArea
public import SmalePugh.Proof.MomentsHigher
import Mathlib.Tactic.Linarith

/-!
# The moment map in the two extreme charts
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Cub
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Polynomial

theorem m4_extreme (q σ : ℝ) (hσ : σ ∈ signs) : m 4 q (σ*q/7) 0 = E q σ := by
  rw [m,moment_r4,E]
  rcases (show σ = 1 ∨ σ = -1 from hσ) with rfl|rfl <;> ring

theorem adaptation : Adaptation :=
  ⟨adapt_eq,adapt_inverse,fun q w h =>
    ⟨moment_m1 q w h,d_moment q w h,m3_zero q w,m4_extreme q⟩⟩

theorem N_ne {q : ℝ} (hq : q ≠ 0) : N q ≠ 0 := by unfold N; positivity

theorem E_ne {q σ : ℝ} (hq : q ≠ 0) (hσ : σ ∈ signs) : E q σ ≠ 0 := by
  unfold E
  rcases (show σ = 1 ∨ σ = -1 from hσ) with rfl|rfl <;> positivity

theorem smooth_m3 : Continuous (fun y : ℝ × ℝ × ℝ => m 3 y.1 y.2.1 y.2.2) := by
  simp only [moment_m3]; fun_prop

end
end SmalePugh.Proof.Cub
end

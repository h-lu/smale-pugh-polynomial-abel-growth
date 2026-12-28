module

public import SmalePugh.Proof.Obstruction
import Mathlib.Tactic.Linarith

/-!
# A difference quotient for perpendicular perturbations of proportional centers
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Cub
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Polynomial

open Inverse
variable (Q : Polynomial ℝ) (u : ℝ)

/-- The proportional case occurs at γ = 0. -/
def pencil (γ : ℝ) := fromPQ (C u * Q + C γ*L) Q 0 0

theorem pencil_center (hQ : Moments.ends (-1) Q) : Center (pencil Q u 0) (-1) := by
  simpa [pencil] using proportional hQ u 1

theorem pencil_a (γ t : ℝ) : (pencil Q u γ).1.eval t = Q.derivative.eval t := by
  simp [pencil,fromPQ]

theorem pencil_b (γ t : ℝ) : (pencil Q u γ).2.eval t =
    u*Q.derivative.eval t + γ*L.derivative.eval t := by
  simp [pencil,fromPQ]

/-- Exact variation equation with no division by γ. -/
def response (γ : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, _ => 0
  | j+2, t => accum (fun s =>
      -(((j:ℝ)+1)*((u*Q.derivative.eval s + γ*L.derivative.eval s)*response γ (j+1) s +
        L.derivative.eval s * jet (pencil Q u 0) (j+1) s) +
        j*Q.derivative.eval s*response γ j s)) t

def sourceTerm (γ : ℝ) (j : ℕ) (s : ℝ) :=
  -(((j:ℝ)+1)*((u*Q.derivative.eval s + γ*L.derivative.eval s)*response Q u γ (j+1) s +
    L.derivative.eval s * jet (pencil Q u 0) (j+1) s) +
    j*Q.derivative.eval s*response Q u γ j s)

theorem response_eq (γ : ℝ) (j : ℕ) :
    response Q u γ (j+2) = accum (sourceTerm Q u γ j) := by
  funext t
  rw [response]
  rfl

theorem continuous_response (i : ℕ) :
    Continuous (fun x : ℝ × ℝ => response Q u x.1 i x.2) := by
  induction i using Nat.twoStepInduction with
  | zero => exact continuous_const
  | one => exact continuous_const
  | more j h h' =>
    simp only [response_eq,accum]
    apply intervalIntegral.continuous_parametric_primitive_of_continuous
      (f := fun γ => sourceTerm Q u γ j)
    have hc := continuous_jet (pencil Q u 0) (j+1)
    unfold Function.uncurry sourceTerm
    fun_prop

theorem continuous_source (γ : ℝ) (j : ℕ) : Continuous (sourceTerm Q u γ j) := by
  have hr (k : ℕ) : Continuous (response Q u γ k) :=
    (continuous_response Q u k).comp (f := fun s => (γ,s)) (continuous_const.prodMk continuous_id)
  have hc := continuous_jet (pencil Q u 0) (j+1)
  unfold sourceTerm
  fun_prop

theorem jet_response (γ : ℝ) (i : ℕ) (t : ℝ) :
    jet (pencil Q u γ) i t = jet (pencil Q u 0) i t + γ*response Q u γ i t := by
  induction i using Nat.twoStepInduction generalizing t with
  | zero => simp [jet,response]
  | one => simp [jet,response]
  | more j h h' =>
    have h₁ : Continuous (fun y => -force (pencil Q u 0) j y) := (continuous_force _ _).neg
    have h₂ : Continuous (fun y => γ * sourceTerm Q u γ j y) := continuous_const.mul (continuous_source Q u γ j)
    rw [jet_integral,jet_integral,response_eq,accum,← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr
    intro s _
    simp only [force,sourceTerm,pencil_a,pencil_b,h s,h' s]
    ring

theorem pencil_jet_zero (hQ : Moments.ends (-1) Q) (j : ℕ) :
    jet (pencil Q u 0) (j+2) 1 = 0 := by
  have hg : I (pencil Q u 0) =ᶠ[𝓝 0] 0 :=
    analyticOrderAt_eq_top.mp (germ_center.mp (pencil_center Q u hQ))
  have ht := tay_congr hg j
  rw [tay_I] at ht
  simpa [tay] using ht

theorem response_endpoint (hQ : Moments.ends (-1) Q) (γ : ℝ) (j : ℕ) :
    jet (pencil Q u γ) (j+2) 1 = γ*response Q u γ (j+2) 1 := by
  rw [jet_response,pencil_jet_zero Q u hQ,zero_add]

theorem realize_response {j : ℕ} {T : ℝ → ℝ} (h₀ : T (-1) = 0)
    (hd : ∀ t, HasDerivAt T (sourceTerm Q u 0 j t) t) :
    response Q u 0 (j+2) = T := by
  rw [response_eq]
  exact funext (accum_start (continuous_source Q u 0 j) h₀ hd)

end
end SmalePugh.Proof.Cub
end

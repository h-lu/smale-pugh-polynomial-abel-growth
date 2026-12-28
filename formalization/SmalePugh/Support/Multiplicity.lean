module

public import SmalePugh.Support.Fixed
public import SmalePugh.Support.Boundary

/-!
# Analytic orders, conjugation and transfer of root bounds (§§7–10)

The closed propositions are obligations for the proof stage. No proof is imported for them.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace SmalePugh.Support.Cubic
@[expose] public section

/-- Analytic order on the full set. A nonzero value contributes zero,
and every distinct zero contributes at least one, even for infinite sets. -/
def AnalyticCounting : Prop :=
  ∀ (𝕂 : Type) [RCLike 𝕂] (f : 𝕂 → 𝕂) (S : Set 𝕂), AnalyticOnNhd 𝕂 f S →
    (∀ z ∈ S, (analyticOrderAt f z = 0 ↔ f z ≠ 0) ∧
      (analyticOrderAt f z = ⊤ ↔ ∀ᶠ w in 𝓝 z, f w = 0)) ∧
    {z ∈ S | f z = 0}.encard ≤ zeros f S ∧
    ((∀ z ∈ S, f z = 0 → analyticOrderAt f z = 1) → zeros f S = {z ∈ S | f z = 0}.encard) ∧
    (∀ T ⊆ S, zeros f S = zeros f T + zeros f (S \ T))

/-- Zero always contributes one isolated fixed point for a noncenter.
It contributes its *divided* order, possibly zero, to the real multiplicity. -/
def RealCounts : Prop :=
  ∀ p, ¬ Center p (-1) →
    mass p = analyticOrderAt (D p) 0 + nonzeroMass p ∧
    signed p (-1) 1 + signed p (-1) (-1) ≤ nonzeroMass p ∧
    count p (-1) = signed p (-1) 1 + signed p (-1) (-1) + 1 ∧
    count p (-1) ≤ mass p + 1 ∧
    ((∀ r ∈ realZeros p, r ≠ 0 → Hyperbolic p (-1) r) →
      count p (-1) = nonzeroMass p + 1)

/-- On a closed disc the non-real contributions come in conjugate pairs.
The real part includes both boundary points. -/
def Parity : Prop :=
  ∀ (p : Pair) (ρ : ℝ), 0 < ρ → Extension p ρ → ¬ Center p (-1) →
    zeros (DC p) (disc ρ) < ⊤ ∧
    ∃ n : ℕ, zeros (DC p) (disc ρ) =
      zeros (D p) {r ∈ realDomain p | |r| ≤ ρ} + ↑(2*n)

/-- The strict boundary inequality rules out zeros of either function on the circle. -/
def Rouche : Prop :=
  ∀ (f g : ℂ → ℂ) (c : ℂ) (ρ : ℝ), 0 < ρ →
    AnalyticOnNhd ℂ f (Metric.closedBall c ρ) →
    AnalyticOnNhd ℂ g (Metric.closedBall c ρ) →
    (∀ z ∈ Metric.sphere c ρ, ‖g z - f z‖ < ‖f z‖) →
    zeros g (Metric.closedBall c ρ) = zeros f (Metric.closedBall c ρ) ∧
    zeros f (Metric.closedBall c ρ) < ⊤

/-- First fix the radius. The index threshold may depend on it. -/
def StableOrder : Prop :=
  ∀ R f g, LimitOn R f g → analyticOrderAt g 0 < ⊤ →
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ < R ∧
      ∀ᶠ n in atTop, zeros (f n) (disc ρ) = analyticOrderAt g 0 ∧
        ∀ z ∈ Metric.sphere (0 : ℂ) ρ, f n z ≠ 0

/-- Local analytic convergence controls real zeros up to the two ends.
An endpoint zero of the limit must be included even for open-interval counts. -/
def StableInterval : Prop :=
  ∀ T f g, 0 < T → Boundary.LocalLimit T f g →
    (∀ᶠ n in atTop, zeros (f n) (Icc 0 T) ≤ zeros g (Icc 0 T)) ∧
    ∀ y ∈ Icc 0 T, analyticOrderAt g y = 1 →
      ∀ V ∈ 𝓝 y, ∀ᶠ n in atTop, ∃ z ∈ V, f n z = 0 ∧ analyticOrderAt (f n) z = 1

end
end SmalePugh.Support.Cubic
end

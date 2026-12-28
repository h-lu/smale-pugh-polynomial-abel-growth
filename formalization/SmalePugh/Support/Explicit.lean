module

public import SmalePugh.Support.Octics

/-!
# Arithmetic margins and the full analytic count at every small scale (§9.5)

The closed propositions are obligations for the proof stage. No proof is imported for them.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace SmalePugh.Support.Cubic
@[expose] public section

def outerR : ℝ := 1/10^4
def radius : ℝ := 1/10^8

/-- For complex scales use the same seven real parameters in the polynomial
formulas. This derivative omits the mean a. -/
def dQ (f : Polynomial ℝ) (δ : ℂ) (t : ℝ) : ℂ :=
  let v := solve f
  Complex.ofReal (Qstar.derivative.eval t) +
    δ^2 * w₂ v * Complex.ofReal (V.derivative.eval t) + δ^4 * (v 2/N 1 : ℝ) * Complex.ofReal (L.derivative.eval t)

def complexA (f : Polynomial ℝ) (δ : ℂ) (t : ℝ) : ℂ :=
  let v := solve f
  dQ f δ t + δ^12 * v 3 * v 5

def complexB (f : Polynomial ℝ) (δ : ℂ) (t : ℝ) : ℂ :=
  let v := solve f
  δ * v 0 * dQ f δ t +
    δ^5 * v 3 * (Complex.ofReal (L.derivative.eval t) + δ^6 * v 4 * Complex.ofReal (U.derivative.eval t) + δ^8 * v 6)

/-- Explicit analytic continuation of the two time coefficients.
Only the scale and state are complex. -/
def ComplexScale : Prop :=
  ∀ i j f, Target i j f →
    (∀ δ t : ℝ, let p := explicitPair f δ
      complexA f δ t = Complex.ofReal (p.1.eval t) ∧ complexB f δ t = Complex.ofReal (p.2.eval t)) ∧
    ∀ δ ∈ disc radius, ∀ t ∈ Icc (-1 : ℝ) 1,
      ‖complexA f δ t - Complex.ofReal (Qstar.derivative.eval t)‖ ≤ 10^8 * ‖δ‖^2 ∧
      ‖complexB f δ t‖ ≤ 10^8 * ‖δ‖ ∧
      ‖complexA f δ t‖ ≤ 21 ∧ ‖complexB f δ t‖ ≤ 1

def scaleVelocity (f : Polynomial ℝ) (δ : ℂ) (t : ℝ) (z : ℂ) : ℂ :=
  complexA f δ t * z^3 + complexB f δ t * z^2

/-- A holomorphic extension in the scale and the backward variable. The
identity on real scales fixes it even at γ = 0 by analytic continuation. -/
def Bidisc : Prop :=
  ∀ i j f, Target i j f →
    ∃ F : ℂ × ℂ → ℂ, AnalyticOnNhd ℂ F (disc radius ×ˢ disc outerR) ∧
      (∀ δ ∈ disc radius, ∀ z ∈ disc outerR, ‖F (δ,z)‖ ≤ 10^49) ∧
      (∀ δ ∈ disc radius, ∀ z ∈ disc outerR, ∃ x,
        Follows (scaleVelocity f δ) 1 (-1) z x ∧
        (∀ t ∈ Icc (-1 : ℝ) 1, ‖x t‖ < 2*outerR) ∧
        x (-1)-z = z^2 * δ^5 * solve f 3 * F (δ,z)) ∧
      (∀ z ∈ disc outerR, F (0,z) = -(∫ t in (-1 : ℝ)..1,
        Complex.ofReal (L.derivative.eval t) * (1-2*Complex.ofReal (Qstar.eval t)*z^2)^(1/2 : ℂ))) ∧
      (∀ δ : ℝ, |δ| ≤ radius → ∀ z ∈ disc outerR,
        let p := explicitPair f δ
        (backward p 1 z).Nonempty ∧
        (∀ x ∈ backward p 1 z, ∀ t ∈ Icc (-1 : ℝ) 1, ‖x t‖ < 2*outerR) ∧
        I p z = (γ f δ : ℂ)*F (δ,z))

/-- Rouché margins on two circles. The first count is with multiplicity. -/
def SmallDisc : Prop :=
  ∀ i j f, Target i j f → ∀ δ ∈ Ioc (0 : ℝ) deltaMax, let p := explicitPair f δ
    let a := (5*E 1 1/8 : ℝ)
    Extension p radius ∧ AnalyticOnNhd ℂ (I p) (disc radius) ∧
    (∀ z : ℂ, ‖z‖ = radius → ‖I p z / γ f δ - (a : ℂ)*z^8‖ < |a| *radius^8) ∧
    (∀ z ∈ disc 32,
      ‖I p (δ*z) / ((γ f δ*δ^8 : ℝ) : ℂ) - evalC (phi 1 1 (solve f)) z‖ < 1/10^38) ∧
    zeros (I p) (disc radius) = 8 ∧ zeros (DC p) (disc radius) = 8 ∧
    (∀ z ∈ disc radius, analyticOrderAt (I p) z = analyticOrderAt (DC p) z)

/-- Quantitative lower bound from the four sign changes and a fourth divided
difference. It includes a = 0. -/
def ExteriorMargin : Prop :=
  ∀ a ∈ Icc (0 : ℝ) (10^16),
    1/10^60 < 5/8*|E 1 1| *((10:ℝ)^16+8)^(-7/2 : ℝ) ∧
    5/8*|E 1 1| *((10:ℝ)^16+8)^(-7/2 : ℝ) ≤
      |intL (fun t => Real.sqrt (a-2*Qstar.eval t))|

/-- The comparison is on the entire trajectory, up to first exit. -/
def Exterior : Prop :=
  ∀ i j f, Target i j f → ∀ δ ∈ Ioc (0 : ℝ) deltaMax, let p := explicitPair f δ
    (∀ r ∈ realDomain p, radius ≤ |r| → let a := r⁻¹^2
      ∀ t ∈ Icc (-1 : ℝ) 1,
        |reciprocal p r t| < 2*10^8 ∧
        |reciprocal p r t ^ 2 - (a-2*Qstar.eval t)| < 1/10^142) ∧
    ∀ r ∈ closed p (-1), |r| < radius

/-- Proposition 9.5. δ ranges over a real interval. Rationality is asserted at
rational scales. Origin parity refers to the order of the undivided displacement. -/
def ExplicitFamilies : Prop :=
  (∀ i j f, Target i j f →
    Tendsto (fun δ => vec (explicitPair f δ)) (𝓝[>] (0 : ℝ)) (𝓝 base) ∧
    ∀ δ ∈ Ioc (0 : ℝ) deltaMax, let p := explicitPair f δ
      p.1.natDegree = 3 ∧ p.2.natDegree = 3 ∧
      (rational δ → RationalCubics p) ∧ Realizes p (-1) i j ∧
      analyticOrderAt (displacement p (-1)) (0 : ℝ) = ↑(2+(i+j)%2) ∧
      mass p = ↑(i+j+(i+j)%2) ∧
      (f = template i j → ∀ ξ : ℝ, ξ ≠ 0 → f.eval ξ = 0 →
        ∃! r : ℝ, r ∈ closed p (-1) ∧ |r-δ*ξ| < δ/4)) ∧
  (∀ i j f, Target i j f → let p := explicitPair f deltaMax
    RationalCubics p ∧ Realizes p (-1) i j ∧
    RationalCubics (toUnit p.1,toUnit p.2) ∧ Realizes (toUnit p.1,toUnit p.2) 0 i j)

end
end SmalePugh.Support.Cubic
end

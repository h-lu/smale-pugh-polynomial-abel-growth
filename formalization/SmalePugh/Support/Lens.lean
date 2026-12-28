module

public import SmalePugh.Support.Planar

/-!
# The two-turn lens, small-height lift and extra ovals (§2.2–2.4)

The closed propositions are obligations for the proof stage. No proof is imported for them.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace SmalePugh.Support.Lens
@[expose] public section

open Planar

/-- Parabolic graph and its derivative. -/
def k (t : ℝ) : ℝ := t * (1 - t)
def dk (t : ℝ) : ℝ := 1 - 2 * t

/-- Both signs use a translation M. The positive case uses a fractional height. -/
def Mode (pos : Bool) (α M : ℝ) : Prop :=
  if pos then M = 0 ∧ ∃ l : ℕ, 1 ≤ l ∧ α = (l : ℝ)⁻¹ else α = 1 ∧ 0 < M

/-- The limiting scalar equation (2.1), including the positive-case weights. -/
def target (p : Pair) (pos : Bool) (α M t h : ℝ) : ℝ :=
  if pos then -(k t ^ α) * p.2.eval t - k t ^ (2*α) * p.1.eval t / h
  else reciprocal p t (h-M)

/-- Polynomial restrictions of the two pairs of perturbation coefficients. -/
structure Coefficients where
  R₀ : BiPoly
  S₀ : BiPoly
  R₁ : BiPoly
  S₁ : BiPoly

def val (f : BiPoly) (t z : ℝ) : ℝ := MvPolynomial.eval ![t,z] f

def Restrict (r : ℕ) (R S : BiPoly) (f : ℝ → ℝ) : Prop :=
  R.totalDegree ≤ r ∧ S.totalDegree ≤ r - 1 ∧
    ∀ t, dk t * val R t (k t) - k t * val S t (k t) = f t

def Data (p : Pair) (pos : Bool) (r : ℕ) (c : Coefficients) : Prop :=
  Restrict r c.R₀ c.S₀ (fun t => -(if pos then k t else 1) * p.2.eval t) ∧
  Restrict r c.R₁ c.S₁ (fun t => -(if pos then k t else 1) * p.1.eval t)

/-- Actual level and its lower section, with maximum level eH = peak α. -/
def height (α e : ℝ) (x : ℝ × ℝ) : ℝ := x.2 ^ α * (k x.1 - x.2) / e
def starZ (α : ℝ) : ℝ := α / (4 * (1 + α))
def peak (α : ℝ) : ℝ := starZ α ^ α * (1/4 - starZ α)
def lower (α : ℝ) : Set (ℝ × ℝ) := {1/2} ×ˢ Ioo 0 (starZ α)
def w (α : ℝ) (x : ℝ × ℝ) : ℝ := (1+α) * x.2 - α * k x.1

/-- This is polynomial also for fractional α. Only the coordinate uses a fractional power. -/
def multiplier (pos : Bool) (e M : ℝ) (x : ℝ × ℝ) : ℝ :=
  if pos then (k x.1 - x.2) / e else x.2 * (k x.1 - x.2) / e - M

/-- Undivided field (2.5). -/
def lens (c : Coefficients) (pos : Bool) (α M e : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  let V := multiplier pos e M x
  let t := x.1
  let z := x.2
  (V * w α x + e * (V * val c.R₀ t z + val c.R₁ t z),
    V*z*dk t + e*z*(V*val c.S₀ t z + val c.S₁ t z))

def allowed (r : ℕ) (pos : Bool) : ℕ := if pos then 2*r-1 else 2*r+1
def bound (r : ℕ) (pos : Bool) : ℕ := if pos then r+2 else r+3

/-- Restriction on z = k and the total degree of the resulting field. -/
def PolynomialLift : Prop :=
  ∀ (p : Pair) (pos : Bool) (r : ℕ), 2 ≤ r → DegreeLE p (allowed r pos) →
    (∃ c, Data p pos r c) ∧
    ∀ c, Data p pos r c → ∀ α M, Mode pos α M → ∀ e : ℝ, 0 < e →
      ∃ f g, DegreeField f g (bound r pos) ∧ field f g = lens c pos α M e

/-- Each reference tube stays strictly positive, and strictly on one side of M. -/
def Reference (p : Pair) (pos : Bool) (α M : ℝ) (I : ℝ × ℝ) (T : ℝ → ℝ) : Prop :=
  ∃ l u : ℝ, 0 < l ∧ l < u ∧ M ∉ Icc l u ∧
    ScalarBracket (target p pos α M) (univ ×ˢ Ioo l u) I T

def areaLimit (p : Pair) (pos : Bool) (α : ℝ) : ℝ :=
  if pos then -(∫ t in (0 : ℝ)..1, k t ^ α * p.2.eval t) else -meanB p

/-- Translation or a common choice of 1/l keeps all signs after the simultaneous shift. -/
def ChooseHeight : Prop :=
  ∀ (p : Pair) (pos : Bool) (N : ℕ) (s : Fin N → ℝ), Selection p pos s →
    ∀ ε : ℝ, 0 < ε → ∃ δ α M : ℝ, 0 < |δ| ∧ |δ| < ε ∧ Mode pos α M ∧
      let q : Pair := (p.1, p.2 + Polynomial.C δ)
      meanB q ≠ 0 ∧ areaLimit q pos α ≠ 0 ∧
        ∃ I : Fin N → ℝ × ℝ, Separated I ∧ ∀ i, ∃ T, Reference q pos α M (I i) T

/-- Lemma 2.2. Each bracket has a genuine analytic first return, uniformly close
as e tends to zero. Reversing time covers a negative multiplier. -/
def BoundedLift : Prop :=
  ∀ (p : Pair) (pos : Bool) (r : ℕ) c α M I T,
    2 ≤ r → Data p pos r c → Mode pos α M → Reference p pos α M I T →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ f g, field f g = lens c pos α M e →
      ∃ σ R, SectionMap f g (lower α) (height α e) σ (Icc I.1 I.2) R ∧
        (∀ h ∈ Icc I.1 I.2, 0 < σ*(if pos then 1 else h-M)) ∧
        (∀ h ∈ Icc I.1 I.2, |R h - T h| < ε) ∧ Bracket (fun h => R h - h) I

/-- Uniform strip estimate before first exit from the chosen height range. -/
def TurnVariation : Prop :=
  ∀ (pos : Bool) (c : Coefficients) (α M l u : ℝ), Mode pos α M →
    0 < l → l < u → M ∉ Icc l u →
    ∃ C : ℝ, 0 < C ∧ ∀ η ∈ Ioo (0 : ℝ) (1/4), ∀ᶠ e in 𝓝[>] (0 : ℝ),
      ∀ (T : ℝ) (z : ℝ → ℝ × ℝ), 0 < T →
      Follows (fun _ x => (multiplier pos e M x)⁻¹ • lens c pos α M e x) 0 T (z 0) z →
      (∀ t ∈ Icc (0 : ℝ) T, let x := z t
        x.1 ∈ Ioo (0 : ℝ) 1 ∧ x.2 ∈ Ioo 0 (k x.1) ∧ height α e x ∈ Icc l u ∧
          (x.1 ≤ η ∨ 1 - η ≤ x.1)) →
      |height α e (z T) - height α e (z 0)| ≤ C * η ^ α

/-- Abel integral in (2.8). The positive part cuts out precisely the oval. -/
def areaTransform (α : ℝ) (F : Polynomial ℝ) (b : ℝ) : ℝ :=
  2 * ∫ z in (0 : ℝ)..(1/4), Real.sqrt (max (z ^ α * (1/4-z) - b) 0) *
    z ^ (α/2 - 1) * F.eval z

/-- The two inverse branches have incompatible orders at zero. -/
def AreaInjective : Prop :=
  ∀ l : ℕ, 1 ≤ l → let α := (l : ℝ)⁻¹
    ∀ F, (∀ b ∈ Ioo 0 (peak α), areaTransform α F b = 0) → F = 0

/-- Clockwise integral by the negative of the Green area density. -/
def oval (c : Coefficients) (α b : ℝ) : ℝ :=
  -(∫ t in (0 : ℝ)..1, ∫ z in (0 : ℝ)..k t,
    if b < z ^ α * (k t-z) then
      z ^ (α-1) * deriv (fun s => val c.R₀ s z) t +
        deriv (fun y => y ^ α * val c.S₀ t y) z else 0)

/-- Displacement of the high returns and the one-sided limit of the area integral. -/
def OvalVariation : Prop :=
  ∀ (p : Pair) (pos : Bool) (r : ℕ) c α M,
    Data p pos r c → Mode pos α M →
    Tendsto (oval c α) (𝓝[>] 0) (𝓝 (areaLimit p pos α)) ∧
    ∀ a b : ℝ, 0 < a → a < b → b < peak α → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ f g, field f g = lens c pos α M e →
      ∃ R, SectionMap f g (lower α) (height α e) 1 (Icc (a/e) (b/e)) R ∧
        ∀ y ∈ Icc a b, |(R (y/e) - y/e) - oval c α y| < ε

/-- The j-th free direction with j ≥ 1. The coefficient sign is clockwise. -/
def direction (α : ℝ) (j : ℕ) : Polynomial ℝ :=
  Polynomial.C (2*(j:ℝ)+2*α+1)*Polynomial.X^j -
    Polynomial.C (((j:ℝ)+α-1)/2)*Polynomial.X^(j-1)

/-- Perturbations keep the same restriction on z=k, including at the two ends. -/
def Vary {r : ℕ} (a : Fin (r-1) → ℝ) (c d : Coefficients) : Prop :=
  c.R₁ = d.R₁ ∧ c.S₁ = d.S₁ ∧ ∀ t z : ℝ,
    val d.R₀ t z = val c.R₀ t z + ∑ i, a i*t*z^(i.val+1) ∧
    val d.S₀ t z = val c.S₀ t z + ∑ i, a i*(2*z-t)*z^i.val

/-- Realization of all r−1 independent changes, with the Green integral computed
before any small parameter is chosen. -/
def FreeOvals : Prop :=
  ∀ (p : Pair) (pos : Bool) (r : ℕ) c α M, 2 ≤ r → Data p pos r c → Mode pos α M →
    (∀ a : Fin (r-1) → ℝ, ∃ d, Data p pos r d ∧ Vary (r := r) a c d ∧
      ∀ b ∈ Ioo 0 (peak α),
        oval d α b = oval c α b - ∑ i, a i * areaTransform α (direction α (i.val+1)) b) ∧
    ∃ b : Fin (r-1) → ℝ, StrictMono b ∧ (∀ i, b i ∈ Ioo 0 (peak α)) ∧
      ∀ y : Fin (r-1) → ℝ, ∃! a : Fin (r-1) → ℝ, ∀ i,
        oval c α (b i) - (∑ j, a j * areaTransform α (direction α (j.val+1)) (b i)) = y i

/-- Fix all the free variations before the singular parameter. Extra crossings go
above any given height, with the bounded reference brackets in the same field. -/
def ExtraOvals : Prop :=
  ∀ (p : Pair) (pos : Bool) (r N : ℕ) (α M : ℝ) (I : Fin N → ℝ × ℝ),
    2 ≤ r → DegreeLE p (allowed r pos) → Mode pos α M → areaLimit p pos α ≠ 0 →
    Separated I → (∀ i, ∃ T, Reference p pos α M (I i) T) →
    ∃ c, Data p pos r c ∧ ∀ L : ℝ, ∀ᶠ e in 𝓝[>] (0 : ℝ),
      ∃ f g, DegreeField f g (bound r pos) ∧ field f g = lens c pos α M e ∧
        Crossings f g (lower α) (height α e) I ∧
        ∃ J : Fin (r-1) → ℝ × ℝ, Crossings f g (lower α) (height α e) J ∧
          (∀ i, L < (J i).1) ∧ (∀ i j, (I i).2 < (J j).1)

end
end SmalePugh.Support.Lens
end

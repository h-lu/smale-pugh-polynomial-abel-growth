module

public import SmalePugh.Support.Radius

/-!
# The quartic density and exclusion up to limiting poles (§8)

The closed propositions are obligations for the proof stage. No proof is imported for them.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace SmalePugh.Support.Cubic
@[expose] public section

open Polynomial

def intL (f : ℝ → ℝ) : ℝ := ∫ t in (-1 : ℝ)..1, L.derivative.eval t * f t

def Y (x : ℝ) : ℝ := -x^4+116*x^2-256*x+960
def G (x : ℝ) : ℝ := -28*x^3-128*x^2+3216*x+8640

def fiber (y : ℝ) : Set ℝ := {x ∈ Ioo (-12 : ℝ) 10 | Y x = y}
def regular (y : ℝ) : Prop := ∀ x ∈ fiber y, deriv Y x ≠ 0

/-- Values on the finitely many critical levels have no effect on the integral. -/
def density (y : ℝ) : ℝ := ∑' x : fiber y, deriv G x / |deriv Y x|

def polePoly (s : ℝ) : ℝ :=
  21*s^6+128*s^5-4044*s^4-9472*s^3+16384*s^2-211968*s+1376256

def Peaks (l b c : ℝ) : Prop :=
  l ∈ Ioo (-9 : ℝ) (-8) ∧ b ∈ Ioo 1 (3/2) ∧ c ∈ Ioo 6 7 ∧
  (∀ x, deriv Y x = 0 ↔ x = l ∨ x = b ∨ x = c) ∧
  0 < Y b ∧ Y b < Y c ∧ Y c < Y l

def LevelIdentities : Prop :=
  (∀ t : ℝ, Y (11*t-1) = 1331*W.eval t ∧ G (11*t-1) = 1331*(77*L.eval t-7*W.eval t)) ∧
  (∀ y, (fiber y).Finite) ∧
  (∃ l b c, Peaks l b c ∧
    (∀ y ∈ Ioo 0 (Y b), (fiber y).encard = 2) ∧
    (∀ y ∈ Ioo (Y b) (Y c), (fiber y).encard = 4) ∧
    (∀ y ∈ Ioo (Y c) (Y l), (fiber y).encard = 2)) ∧
  (∀ r ∈ Icc (2 : ℝ) 3, 0 < polePoly (-r)) ∧
  (∀ r ∈ Ici (12 : ℝ), 0 < deriv (fun x => polePoly (-x)/x^4) r) ∧
  (∀ j : ℕ, j ≤ 3 → intL (fun t => W.eval t ^ j) = 0) ∧
  intL (fun t => W.eval t ^ 4) = -33554432/101846745

/-- Density and four changes of sign, including changes across critical levels.
Nontriviality on every open subinterval rules out spurious break points. -/
def FourChanges : Prop :=
  ∀ l b c : ℝ, Peaks l b c →
    MeasureTheory.IntegrableOn density (Icc 0 (Y l)) ∧
    (∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 (Y l)) →
      (∫ y in (0 : ℝ)..Y l, density y*f y) = 1331*77*intL (fun t => f (1331*W.eval t))) ∧
    (∀ a b₀ : ℝ, 0 ≤ a → a < b₀ → b₀ ≤ Y l → ∃ y ∈ Ioo a b₀, regular y ∧ density y ≠ 0) ∧
    ∃ (x : Fin 4 → ℝ) (σ : ℝ), StrictMono x ∧ (∀ i, x i ∈ Ioo 0 (Y l)) ∧ σ ∈ signs ∧
      ∀ y ∈ Ioo 0 (Y l), regular y → 0 ≤ σ*density y*∏ i, (y-x i)

/-- Lemma 8.1 includes equality in the radicand constraint. -/
def RadicalNonvanishing : Prop :=
  ∀ a b : ℝ, b ≠ 0 → (∀ t ∈ Icc (-1 : ℝ) 1, 0 ≤ a+b*W.eval t) →
    intL (fun t => Real.sqrt (a+b*W.eval t)) ≠ 0

def reciprocal (p : Pair) (r t : ℝ) := (path p (-1) r t)⁻¹

/-- The exact identity divides by 1+uy, never by the limiting y. -/
def Integrated : Prop :=
  ∀ (p : Pair) (r u : ℝ), r ∈ closed p (-1) → r ≠ 0 →
    (∀ t ∈ Icc (-1 : ℝ) 1, 1+u*reciprocal p r t ≠ 0) →
    (∫ t in (-1 : ℝ)..1, p.1.eval t) +
      (∫ t in (-1 : ℝ)..1, (p.2.eval t-u*p.1.eval t)*reciprocal p r t /
        (1+u*reciprocal p r t)) = 0

/-- Extraction on arbitrary closed graphs away from the origin. The initial
reciprocal may tend to zero, and so may its minimum in the interior. -/
def PolePassage : Prop :=
  ∀ (p : ℕ → Pair) (r u : ℕ → ℝ) (Q : Polynomial ℝ) (δ : ℝ),
    Q.natDegree ≤ 4 → Moments.ends (-1) Q → 0 < δ →
    (∀ i, DegreeLE (p i) 3 ∧ r i ∈ closed (p i) (-1) ∧ δ ≤ |r i|) →
    Tendsto (fun i => vec (p i)) atTop (𝓝 (vec (Q.derivative,0))) →
    Tendsto u atTop (𝓝 0) →
    ∃ (l : ℕ → ℕ) (σ z : ℝ), StrictMono l ∧ σ ∈ signs ∧ 0 ≤ z ∧
      Tendsto (fun i => (r (l i))⁻¹ ^ 2) atTop (𝓝 z) ∧
      (∀ t ∈ Icc (-1 : ℝ) 1, 0 ≤ z-2*Q.eval t) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ t ∈ Icc (-1 : ℝ) 1,
        let y := reciprocal (p (l i)) (r (l i)) t
        0 < σ*y ∧ 1/2 < 1 + u (l i)*y ∧ |y-σ*Real.sqrt (z-2*Q.eval t)| < ε

/-- The chart identity before integration and exclusion on the whole of the
real domain outside any fixed small interval. -/
def NoOuter : Prop :=
  (∀ x : Chart, x.valid → x 1 ≠ 0 → let u := x 0/x 1
    x.data.2 - C u*x.data.1 =
      C (x 8-u*x 7) - C ((x 1)⁻¹)*(C (x 6)*U.derivative + C x.beta*L.derivative)) ∧
  ∀ (u : ℕ → Chart) (x : Chart), (∀ i, (u i).valid ∧ NormalizedNoncenter (u i).data) →
    ExtremalLimit u x → ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop,
      ∀ r ∈ closed (u i).data (-1), |r| < δ

/-- One radius works for both the disc bound and the union bound at every
smaller radius. A duplicated real point contributes its order just once. -/
def JointBound : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ ρ ∈ Ioc (0 : ℝ) r, ∀ p : Pair, NormalizedNoncenter p →
    Extension p ρ ∧ zeros (DC p) (disc ρ) ≤ 8 ∧
      (7 ≤ zeros (DC p) (disc ρ) → zeros (DC p) (joined p ρ) ≤ 8)

end
end SmalePugh.Support.Cubic
end

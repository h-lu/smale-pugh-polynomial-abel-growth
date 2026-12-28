module
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Instances.ENat

/-!
# Polynomial Abel equations
Haibo Lu, *Bounds and growth for closed solutions of polynomial Abel equations*,
28 December 2026. The initial time a is 0 or −1. All return maps end at time 1.
Both state fields use real time. All six proofs are deliberately open.
-/

set_option autoImplicit false
noncomputable section
open Set Topology
namespace SmalePugh
@[expose] public section
/-- Global real time polynomials, ordered as the cubic and quadratic coefficients. -/
abbrev Pair := Polynomial ℝ × Polynomial ℝ

/-- Both time degrees are bounded. Zero polynomials are allowed at every bound. -/
def DegreeLE (p : Pair) (d : ℕ) : Prop :=
  p.1.natDegree ≤ d ∧ p.2.natDegree ≤ d

variable {𝕂 : Type} [RCLike 𝕂]
/-- The actual Abel velocity at time t and scalar state z. -/
def velocity (p : Pair) (t : ℝ) (z : 𝕂) : 𝕂 :=
  algebraMap ℝ 𝕂 (p.1.eval t) * z ^ 3 + algebraMap ℝ 𝕂 (p.2.eval t) * z ^ 2

/-- A finite path on the entire segment, with the ODE imposed up to both ends.
Only values on the segment matter, including when a shot goes backwards. -/
def Solves (p : Pair) (a b : ℝ) (r : 𝕂) (x : ℝ → 𝕂) : Prop :=
  x a = r ∧ ContinuousOn x (uIcc a b) ∧
    ∀ t ∈ uIcc a b, HasDerivWithinAt x (velocity p t (x t)) (uIcc a b) t

/-- Maximal domain of the time-one endpoint, with no size or closure restriction. -/
def domain (p : Pair) (a : ℝ) : Set 𝕂 := {r | ∃ x, Solves p a 1 r x}

/-- The solution from r on [a,1]. The exterior zero function is unused. -/
def path (p : Pair) (a : ℝ) (r : 𝕂) : ℝ → 𝕂 :=
  open Classical in if h : ∃ x, Solves p a 1 r x then h.choose else 0

/-- Endpoint of that path, used on the open domain of existence. -/
def ret (p : Pair) (a : ℝ) (r : 𝕂) : 𝕂 := path p a r 1

/-- Initial values of real closed solutions on the full interval. -/
def closed (p : Pair) (a : ℝ) : Set ℝ :=
  {r | r ∈ domain p a ∧ ret p a r = r}

/-- Fixed points isolated among all fixed points, including zero if isolated. -/
def isolated (p : Pair) (a : ℝ) : Set ℝ :=
  {r ∈ closed p a | ∃ ε : ℝ, 0 < ε ∧ ∀ s ∈ closed p a, |s - r| < ε → s = r}

/-- Identity of the return germ at the origin. -/
def Center (p : Pair) (a : ℝ) : Prop := closed p a ∈ 𝓝 (0 : ℝ)

/-- Hyperbolicity requires the derivative of the actual return to exist and differ from one. -/
def Hyperbolic (p : Pair) (a r : ℝ) : Prop :=
  r ∈ closed p a ∧ ∃ v : ℝ, v ≠ 1 ∧ HasDerivAt (ret p a) v r

/-- Number of distinct isolated initial values. An infinite set gives infinity. -/
def count (p : Pair) (a : ℝ) : ℕ∞ := (isolated p a).encard

/-- Positive count for σ = 1, negative count for σ = −1. -/
def signed (p : Pair) (a σ : ℝ) : ℕ∞ :=
  {r ∈ isolated p a | 0 < σ * r}.encard

/-- Polynomial Smale–Pugh number, allowing unbounded suprema. -/
def HP (d : ℕ) : ℕ∞ := ⨆ p : Pair, ⨆ (_ : DegreeLE p d), count p 0

/-- Corresponding supremum for positive solutions only. -/
def Hplus (d : ℕ) : ℕ∞ := ⨆ p : Pair, ⨆ (_ : DegreeLE p d), signed p 0 1

/-- A polynomial in the two planar coordinates. -/
abbrev BiPoly := MvPolynomial (Fin 2) ℝ

/-- Autonomous velocity of a real planar polynomial field. -/
def field (f g : BiPoly) (z : ℝ × ℝ) : ℝ × ℝ :=
  (MvPolynomial.eval ![z.1, z.2] f, MvPolynomial.eval ![z.1, z.2] g)

/-- An entire nonconstant periodic solution counted by its geometric image. -/
def Orbit (f g : BiPoly) (S : Set (ℝ × ℝ)) : Prop :=
  ∃ z : ℝ → ℝ × ℝ, (∀ t, HasDerivAt z (field f g (z t)) t) ∧
    (∃ τ : ℝ, 0 < τ ∧ Function.Periodic z τ) ∧ (∃ s t, z s ≠ z t) ∧ range z = S

/-- A neighborhood of S contains no other whole periodic orbit of the same field. -/
def LimitCycle (f g : BiPoly) (S : Set (ℝ × ℝ)) : Prop :=
  Orbit f g S ∧ ∃ U, IsOpen U ∧ S ⊆ U ∧ ∀ C, Orbit f g C → C ⊆ U → C = S

/-- Planar Hilbert number. Both components have total degree at most D. -/
def Hpl (D : ℕ) : ℕ∞ :=
  ⨆ f : BiPoly, ⨆ g : BiPoly, ⨆ (_ : f.totalDegree ≤ D), ⨆ (_ : g.totalDegree ≤ D),
    {S | LimitCycle f g S}.encard

/-- External statement (P). The finite bound depends only on the degree. -/
def PlanarUniformity : Prop := ∀ D : ℕ, 1 ≤ D → ∃ B : ℕ, Hpl D ≤ B

/-- The integer n in the third comparison. -/
def compressionDegree (d : ℕ) : ℕ :=
  ⌈(Real.sqrt (8 * (d : ℝ) + 65) - 3) / 2⌉₊

/-- The largest absolute monomial coefficient, including the constant term. -/
def coeffNorm (f : Polynomial ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (f.natDegree + 1) => |f.coeff i|)

/-- State scale in the working time coordinate. -/
def scale (p : Pair) : ℝ := max (Real.sqrt (coeffNorm p.1)) (coeffNorm p.2)

/-- The two coefficient sizes satisfy the paper's weighted normalization. -/
def Normalized (p : Pair) : Prop := scale p = 1

/-- Strict sign change in the interior of the unit interval. -/
def ChangesSign (g : Polynomial ℝ) : Prop :=
  (∃ t ∈ Ioo (0 : ℝ) 1, 0 < g.eval t) ∧ (∃ t ∈ Ioo (0 : ℝ) 1, g.eval t < 0)

/-- Floor of the growth threshold. Comparing strictly to this integer is exact. -/
def growth (c : ℝ) (d : ℕ) : ℕ∞ :=
  (⌊(d : ℝ) ^ (c * Real.sqrt (Real.log (Real.log d)))⌋₊ : ℕ)

/-- All hyperbolic solutions on the indicated side of zero on [0,1]. -/
def branch (p : Pair) (σ : ℝ) : Set ℝ :=
  {r | 0 < σ * r ∧ Hyperbolic p 0 r}

/-- The graph is a real rational function of time without poles on [0,1]. -/
def RationalGraph (p : Pair) (r : ℝ) : Prop :=
  r ∈ closed p 0 ∧ ∃ f g : Polynomial ℝ, ∀ t ∈ Icc (0 : ℝ) 1,
    g.eval t ≠ 0 ∧ path p 0 r t = f.eval t / g.eval t

/-- Initial values of positive hyperbolic graphs lying strictly below the graph from z. -/
def below (p : Pair) (z : ℝ) : Set ℝ :=
  {r ∈ branch p 1 | ∀ t ∈ Icc (0 : ℝ) 1, path p 0 r t < path p 0 z t}

/-- Hyperbolic graphs that remain in the punctured strip at every time. -/
def small (p : Pair) (σ r : ℝ) : Set ℝ :=
  {z ∈ branch p σ | ∀ t ∈ Icc (0 : ℝ) 1, 0 < |path p 0 z t| ∧ |path p 0 z t| < r}

/-- Large initial amplitudes. There is no lower bound on later amplitudes. -/
def large (p : Pair) (σ R : ℝ) : Set ℝ := {z ∈ branch p σ | R < |z|}

/-- Return displacement in the original initial coordinate. -/
def displacement (p : Pair) (a : ℝ) (z : 𝕂) : 𝕂 := ret p a z - z

/-- (T(z) − z)/z² with its analytic value ∫ B at zero. -/
def deflated (p : Pair) (a : ℝ) (z : 𝕂) : 𝕂 :=
  open Classical in
  if z = 0 then algebraMap ℝ 𝕂 (∫ t in a..1, p.2.eval t) else displacement p a z / z ^ 2

/-- Real divided displacement on the symmetric interval. -/
def D (p : Pair) : ℝ → ℝ := deflated p (-1)

/-- Its complex counterpart, obtained by solving the ODE in complex state. -/
def DC (p : Pair) : ℂ → ℂ := deflated p (-1)

/-- The full symmetric-interval real return domain. -/
def realDomain (p : Pair) : Set ℝ := domain p (-1)

/-- Sum of analytic orders over all points of S. Infinite mass is allowed. -/
def zeros (f : 𝕂 → 𝕂) (S : Set 𝕂) : ℕ∞ := ∑' z : S, analyticOrderAt f z

/-- The closed complex disc, including its boundary. -/
def disc (ρ : ℝ) : Set ℂ := Metric.closedBall 0 ρ

/-- A single set union, so that real points of the disc are counted only once. -/
def joined (p : Pair) (ρ : ℝ) : Set ℂ := disc ρ ∪ Complex.ofReal '' realDomain p

/-- Actual complex solutions, analytic extension and compatibility on the entire real interval. -/
def Extension (p : Pair) (ρ : ℝ) : Prop :=
  joined p ρ ⊆ domain p (-1) ∧ AnalyticOnNhd ℂ (ret p (-1)) (joined p ρ) ∧
  AnalyticOnNhd ℂ (DC p) (joined p ρ) ∧ AnalyticOnNhd ℝ (D p) (realDomain p) ∧
  ∀ r ∈ realDomain p, DC p r = (D p r : ℂ) ∧ analyticOrderAt (DC p) r = analyticOrderAt (D p) r

/-- A normalized pair of degree at most three with nonidentity return germ on [−1,1]. -/
def NormalizedNoncenter (p : Pair) : Prop := DegreeLE p 3 ∧ Normalized p ∧ ¬ Center p (-1)

/-- Both time polynomials have actual degree three and rational coefficients. -/
def RationalCubics (p : Pair) : Prop :=
  p.1.natDegree = 3 ∧ p.2.natDegree = 3 ∧
  ∀ n : ℕ, (∃ q : ℚ, p.1.coeff n = q) ∧ (∃ q : ℚ, p.2.coeff n = q)

/-- The two distinct isolated counts over the whole return domain. -/
def Split (p : Pair) (a : ℝ) (i j : ℕ) : Prop :=
  signed p a 1 = i ∧ signed p a (-1) = j

/-- Full-domain attainment with isolated zero and hyperbolicity at every other fixed point. -/
def Realizes (p : Pair) (a : ℝ) (i j : ℕ) : Prop :=
  Split p a i j ∧ 0 ∈ isolated p a ∧ count p a = ↑(i + j + 1) ∧
    ∀ z ∈ closed p a, z ≠ 0 → Hyperbolic p a z

/-- Simple real zeros of D on the indicated side within a prescribed open radius. -/
def simpleNear (p : Pair) (σ ε : ℝ) : Set ℝ :=
  {z ∈ realDomain p | 0 < σ * z ∧ |z| < ε ∧ D p z = 0 ∧ analyticOrderAt (D p) z = 1}

/-- Full eight-dimensional coefficient space with its finite product topology. -/
abbrev Cubics := (Fin 4 → ℝ) × (Fin 4 → ℝ)

/-- The four entries in ascending monomial order. -/
def cubic (v : Fin 4 → ℝ) : Polynomial ℝ :=
  ∑ i : Fin 4, Polynomial.C (v i) * Polynomial.X ^ i.val

/-- Interpret a point of coefficient space as an ordered pair of polynomials. -/
def pair (v : Cubics) : Pair := (cubic v.1, cubic v.2)

/-- The center (1 − 5t − 3t² + 11t³, 0). -/
def base : Cubics := (![1, -5, -3, 11], 0)

/-- Entire real zeros of D including a zero at the origin if present. -/
def realZeros (p : Pair) : Set ℝ := {r ∈ realDomain p | D p r = 0}

/-- Real zero count of D with multiplicity on the whole domain. -/
def mass (p : Pair) : ℕ∞ := zeros (D p) (realDomain p)

/-- All real roots, with multiplicity, obey the alternative in Theorem 1.6. -/
def Alternative (p : Pair) (r₀ : ℝ) : Prop :=
  AnalyticOnNhd ℝ (D p) (realDomain p) ∧
  (mass p ≤ 4 ∨ ((mass p = 6 ∨ mass p = 8) ∧ ∀ r ∈ realZeros p, |r| < r₀))

/-- Exactly four real zeros, all simple and outside the prescribed interval. -/
def FourOutside (p : Pair) (r₀ : ℝ) : Prop :=
  ¬ Center p (-1) ∧ mass p = 4 ∧ (realZeros p).encard = 4 ∧
    ∀ r ∈ realZeros p, r₀ ≤ |r| ∧ analyticOrderAt (D p) r = 1


/-- Theorem 1.1. All three comparisons are unconditional, even at infinity. -/
theorem theorem11 :
    (∀ r d : ℕ, 2 ≤ r → d ≤ 2 * r + 1 → HP d + ↑(r - 2) ≤ Hpl (r + 3)) ∧
    (∀ r d : ℕ, 2 ≤ r → d ≤ 2 * r - 1 → Hplus d + ↑(r - 1) ≤ Hpl (r + 2)) ∧
    (∀ d : ℕ, 1 ≤ d → HP d + 1 ≤ Hpl (compressionDegree d + 3)) := by
  sorry

/-- Corollary 1.2. Under (P), each finite degree gives a finite, attained supremum. -/
theorem corollary12 (hP : PlanarUniformity) :
    ∀ d : ℕ, HP d < ⊤ ∧ ∃ p : Pair, DegreeLE p d ∧ count p 0 = HP d := by
  sorry

/-- Theorem 1.3. One exponent constant works for both prescriptions and every g.
The positive graphs counted in the second prescription all lie below the extra one. -/
theorem theorem13 :
    ∃ c : ℝ, 0 < c ∧ ∀ g : Polynomial ℝ, ChangesSign g →
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      (∃ B : Polynomial ℝ, B.natDegree ≤ d ∧ (∫ t in (0 : ℝ)..1, B.eval t) = 0 ∧
        ∀ σ ∈ ({1, -1} : Set ℝ), growth c d < (branch (g, B) σ).encard) ∧
      (∃ A : Polynomial ℝ, A.natDegree ≤ d ∧
        growth c d < (branch (A, g) (-1)).encard ∧
        ∃ z ∈ branch (A, g) 1, RationalGraph (A, g) z ∧
          growth c d < (below (A, g) z).encard) := by
  sorry

/-- Theorem 1.4. The degree threshold precedes both radii. All four counts
hold for the same normalized pair. The ceiling expresses the non-strict bound. -/
theorem theorem14 :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
    ∀ r R : ℝ, 0 < r → r < R →
    ∃ p : Pair, DegreeLE p d ∧ Normalized p ∧ ∀ σ ∈ ({1, -1} : Set ℝ),
      (⌈2 * (d : ℝ) - C * Real.sqrt d⌉₊ : ℕ∞) ≤ (small p σ r).encard ∧
      growth c d < (large p σ R).encard := by
  sorry

/-- Theorem 1.5. Full counts on [0,1], then uniform local and joint bounds
on [−1,1]. The latter use the divided displacement, including its order at zero. -/
theorem theorem15 :
    (∀ k : ℕ, k ≤ 8 → ∃ p : Pair, RationalCubics p ∧ Realizes p 0 k (8 - k)) ∧
    (∀ d : ℕ, 3 ≤ d → d ≤ 12 → ↑(4 * d - 3) ≤ HP d) ∧
    ∃ ρ : ℝ, 0 < ρ ∧
      (∀ p : Pair, NormalizedNoncenter p →
        Extension p ρ ∧ zeros (DC p) (disc ρ) ≤ 8 ∧
        (∀ r ∈ realZeros p, r ≠ 0 → |r| ≤ ρ → analyticOrderAt (D p) r ≤ 7) ∧
        (7 ≤ zeros (DC p) (disc ρ) → zeros (DC p) (joined p ρ) ≤ 8)) ∧
      (∀ k : ℕ, k ≤ 8 → ∀ ε : ℝ, 0 < ε → ε ≤ ρ →
        ∃ p : Pair, NormalizedNoncenter p ∧ (simpleNear p 1 ε).encard = ↑k ∧
          (simpleNear p (-1) ε).encard = ↑(8 - k)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ p : Pair, NormalizedNoncenter p ∧
        ∃ r ∈ realZeros p, r ≠ 0 ∧ |r| < ε ∧ analyticOrderAt (D p) r = 7) := by
  sorry

/-- Theorem 1.6. Whole-domain multiplicities and the distinct sign counts in a
full open neighborhood. The maximum nine is local in coefficient space. -/
theorem theorem16 :
    ∀ r₀ : ℝ, 0 < r₀ → ∃ U : Set Cubics, IsOpen U ∧ base ∈ U ∧
      (∀ u ∈ U, ¬ Center (pair u) (-1) → Alternative (pair u) r₀) ∧
      (∃ u ∈ U, FourOutside (pair u) r₀) ∧
      (∀ i j : ℕ, (∃ u ∈ U, Split (pair u) (-1) i j) ↔ i + j ≤ 8) ∧
      (∀ i j : ℕ, i + j ≤ 8 → ∀ V ∈ 𝓝 base,
        ∃ u ∈ U ∩ V, RationalCubics (pair u) ∧ Realizes (pair u) (-1) i j) ∧
      (∀ u ∈ U, count (pair u) (-1) ≤ 9) ∧
      (∃ u ∈ U, count (pair u) (-1) = 9) := by
  sorry

end
end SmalePugh
end

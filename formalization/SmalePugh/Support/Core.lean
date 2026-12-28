module

public import SmalePugh.Definitions
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Return domains, multiplicities and changes of coordinates (§1)

The closed propositions are obligations for the proof stage. No proof is imported for them.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace SmalePugh.Support
@[expose] public section

/-- Ordinary solution on a real time segment, with initial point at either end. -/
def Follows {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ → E → E) (a b : ℝ) (u : E) (x : ℝ → E) : Prop :=
  x a = u ∧ ContinuousOn x (uIcc a b) ∧
    ∀ t ∈ uIcc a b, HasDerivWithinAt x (F t (x t)) (uIcc a b) t

/-- Uniform C¹ closeness, including actual ambient differentiability at both endpoints. -/
def CloseC1 (K : Set ℝ) (ε : ℝ) (f g : ℝ → ℝ) : Prop :=
  ∀ r ∈ K, DifferentiableAt ℝ f r ∧ DifferentiableAt ℝ g r ∧
    |f r - g r| + |deriv f r - deriv g r| < ε

/-- The two signs, used for both shooting and counting. -/
def signs : Set ℝ := {1, -1}

/-- Compact, nonempty, positive interval. -/
def PositiveInterval (K : Set ℝ) : Prop := ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ K = Icc a b

/-- A family of pairwise disjoint, nondegenerate closed intervals. -/
def Separated {n : ℕ} (I : Fin n → ℝ × ℝ) : Prop :=
  (∀ i, (I i).1 < (I i).2) ∧ ∀ i j, i ≠ j →
    Disjoint (Icc (I i).1 (I i).2) (Icc (I j).1 (I j).2)

/-- An interval with strict opposite signs, avoiding any need to sample zeros. -/
def Bracket (f : ℝ → ℝ) (I : ℝ × ℝ) : Prop :=
  I.1 < I.2 ∧ ContinuousOn f (Icc I.1 I.2) ∧ f I.1 * f I.2 < 0

/-- A bracket with a uniformly noncritical graph on its closed interval. -/
def SimpleBracket (f : ℝ → ℝ) (I : ℝ × ℝ) : Prop :=
  Bracket f I ∧ ∀ r ∈ Icc I.1 I.2, ∃ v : ℝ, v ≠ 0 ∧ HasDerivAt f v r

/-- Uniqueness is on the segment. Exterior representatives can differ. -/
def PathUniqueness : Prop :=
  ∀ (𝕂 : Type) [RCLike 𝕂] (p : Pair) (a b : ℝ) (r : 𝕂) (x y : ℝ → 𝕂),
    Solves p a b r x → Solves p a b r y → EqOn x y (uIcc a b)

/-- Actual choice, a neighborhood of each trajectory, and the variational multiplier. -/
def AnalyticFlow : Prop :=
  ∀ (𝕂 : Type) [RCLike 𝕂] (p : Pair) (a : ℝ), a < 1 →
    (0 : 𝕂) ∈ domain p a ∧ IsOpen (domain p a : Set 𝕂) ∧
    AnalyticOnNhd 𝕂 (ret p a) (domain p a : Set 𝕂) ∧
    AnalyticOnNhd 𝕂 (deflated p a) (domain p a : Set 𝕂) ∧
    ∀ r : 𝕂, r ∈ domain p a →
      Solves p a 1 r (path p a r) ∧
      (∀ x, Solves p a 1 r x → x 1 = ret p a r ∧ EqOn x (path p a r) (Icc a 1)) ∧
      (∀ t ∈ Icc a 1, AnalyticAt 𝕂 (fun s => path p a s t) r) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ s in 𝓝 r,
        s ∈ domain p a ∧ ∀ t ∈ Icc a 1, ‖path p a s t - path p a r t‖ < ε) ∧
      HasDerivAt (ret p a) (NormedSpace.exp (∫ t in a..1,
        3 * algebraMap ℝ 𝕂 (p.1.eval t) * path p a r t ^ 2 +
        2 * algebraMap ℝ 𝕂 (p.2.eval t) * path p a r t)) r

/-- No gaps in the real domain. Trajectories remain strictly ordered, including at the ends. -/
def RealOrder : Prop :=
  ∀ (p : Pair) (a : ℝ), a < 1 →
    OrdConnected (domain p a : Set ℝ) ∧
    (∀ t ∈ Icc a 1, path p a (0 : ℝ) t = 0 ∧
      StrictMonoOn (fun r : ℝ => path p a r t) (domain p a)) ∧
    (∀ r : ℝ, r ∈ domain p a → 0 < deriv (ret p a) r) ∧
    deriv (ret p a) (0 : ℝ) = 1

/-- Blow-up at a finite boundary is tested along whole paths. No terminal limit is presumed. -/
def BoundaryEscape : Prop :=
  ∀ (p : Pair) (a r : ℝ), a < 1 → r ∈ frontier (domain p a : Set ℝ) →
    ∀ M : ℝ, ∀ᶠ s in 𝓝[domain p a] r, ∃ t ∈ Icc a 1, M < |path p a s t|

/-- Germ identity gives an identity throughout the interval. Every noncenter fixed point
is isolated, including the origin. Infinite discrete sets are still allowed a priori. -/
def IdentityDichotomy : Prop :=
  ∀ (p : Pair) (a : ℝ), a < 1 →
    (Center p a ↔ closed p a = domain p a) ∧
    (Center p a → isolated p a = ∅ ∧ count p a = 0) ∧
    (¬ Center p a → isolated p a = closed p a ∧ (0 : ℝ) ∈ isolated p a) ∧
    (∀ r, Hyperbolic p a r → r ∈ isolated p a ∧ r ≠ 0) ∧
    count p a = signed p a 1 + signed p a (-1) +
      (open Classical in if Center p a then 0 else 1)

/-- Taylor coefficient, analytic division and the extra order two only at the origin. -/
def Deflation : Prop :=
  ∀ (𝕂 : Type) [RCLike 𝕂] (p : Pair) (a : ℝ), a < 1 →
    (iteratedDeriv 2 (ret p a) (0 : 𝕂) = 2 * deflated p a (0 : 𝕂)) ∧
    ∀ r : 𝕂, r ∈ domain p a →
      displacement p a r = r ^ 2 * deflated p a r ∧
      analyticOrderAt (displacement p a) r =
        (open Classical in if r = 0 then 2 else 0) + analyticOrderAt (deflated p a) r

/-- Real restriction, complexification and conjugation. The joint region is a set union. -/
def ComplexAgreement : Prop :=
  ∀ p : Pair, (∃ ρ : ℝ, 0 < ρ ∧ Extension p ρ) ∧
    (∀ r : ℝ, ((r : ℂ) ∈ domain p (-1) ↔ r ∈ realDomain p) ∧
      (r ∈ realDomain p → ∀ t ∈ Icc (-1 : ℝ) 1,
        path p (-1) (r : ℂ) t = (path p (-1) r t : ℂ))) ∧
    (∀ z : ℂ, z ∈ domain p (-1) →
      (star z) ∈ domain p (-1) ∧ DC p (star z) = star (DC p z) ∧
      analyticOrderAt (DC p) (star z) = analyticOrderAt (DC p) z) ∧
    (∀ ρ : ℝ, 0 < ρ → Extension p ρ →
      zeros (DC p) (joined p ρ) = zeros (DC p) (disc ρ) +
        zeros (D p) {r ∈ realDomain p | ρ < |r|})

/-- Nonzero simple divided roots correspond to hyperbolic solutions. -/
def SimpleReturn : Prop :=
  ∀ (p : Pair) (a r : ℝ), a < 1 → r ≠ 0 →
    (r ∈ closed p a ↔ r ∈ domain p a ∧ deflated p a r = 0) ∧
    (Hyperbolic p a r ↔ r ∈ domain p a ∧ analyticOrderAt (deflated p a) r = 1)

/-- Coefficient chart for joint dependence in all degrees. -/
abbrev Coeff (d : ℕ) := (Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ)

/-- Real monomial polynomial in a finite coefficient chart. -/
def poly {n : ℕ} (v : Fin n → ℝ) : Polynomial ℝ :=
  ∑ i : Fin n, Polynomial.C (v i) * Polynomial.X ^ i.val

/-- Polynomial pair associated with the chart. -/
def dataPair {d : ℕ} (v : Coeff d) : Pair := (poly v.1, poly v.2)

/-- Coverage and analytic dependence at every admissible pair and initial value. -/
def ParameterDependence : Prop :=
  ∀ (d : ℕ) (a : ℝ), a < 1 →
    (∀ p : Pair, DegreeLE p d ↔ ∃! v : Coeff d, dataPair v = p) ∧
    IsOpen {z : Coeff d × ℝ | z.2 ∈ domain (dataPair z.1) a} ∧
    ∀ z : Coeff d × ℝ, z.2 ∈ domain (dataPair z.1) a →
      AnalyticAt ℝ (fun w : Coeff d × ℝ => ret (dataPair w.1) a w.2) z ∧
      AnalyticAt ℝ (fun w : Coeff d × ℝ => deflated (dataPair w.1) a w.2) z

/-- Affine change from the symmetric time interval to [0,1]. -/
def toUnit (f : Polynomial ℝ) : Polynomial ℝ :=
  2 * f.comp (2 * Polynomial.X - 1)

/-- Time change preserves all paths, hence endpoints, orders and real counts. -/
def AffineTime : Prop :=
  ∀ p : Pair, let q : Pair := (toUnit p.1, toUnit p.2)
    (∀ d, DegreeLE q d ↔ DegreeLE p d) ∧ (RationalCubics q ↔ RationalCubics p) ∧
    (∀ (𝕂 : Type) [RCLike 𝕂] (r : 𝕂),
      (r ∈ domain q 0 ↔ r ∈ domain p (-1)) ∧ (r ∈ domain p (-1) →
        (∀ u ∈ Icc (0 : ℝ) 1, path q 0 r u = path p (-1) r (2*u - 1)) ∧
        ret q 0 r = ret p (-1) r ∧
        analyticOrderAt (deflated q 0) r = analyticOrderAt (deflated p (-1)) r)) ∧
    isolated q 0 = isolated p (-1) ∧ (∀ r, Hyperbolic q 0 r ↔ Hyperbolic p (-1) r)

/-- Pair for X = s x. Negative s also covers reflection. -/
def rescale (s : ℝ) (p : Pair) : Pair :=
  (Polynomial.C (1 / s ^ 2) * p.1, Polynomial.C (1 / s) * p.2)

/-- Exact normalization in the current time variable. -/
def StateChange : Prop :=
  (∀ f : Polynomial ℝ, (∀ i, |f.coeff i| ≤ coeffNorm f) ∧
    (∃ i, |f.coeff i| = coeffNorm f) ∧ (coeffNorm f = 0 ↔ f = 0)) ∧
  (∀ p : Pair, p ≠ 0 → 0 < scale p ∧ Normalized (rescale (scale p) p)) ∧
  ∀ (p : Pair) (a s : ℝ), a < 1 → s ≠ 0 →
    let q := rescale s p
    (∀ d, DegreeLE q d ↔ DegreeLE p d) ∧ (Center q a ↔ Center p a) ∧
    (∀ (𝕂 : Type) [RCLike 𝕂] (r : 𝕂), let S := algebraMap ℝ 𝕂 s
      (S*r ∈ domain q a ↔ r ∈ domain p a) ∧ (r ∈ domain p a →
        (∀ t ∈ Icc a 1, path q a (S*r) t = S * path p a r t) ∧
        deflated q a (S*r) = deflated p a r / S ∧
        analyticOrderAt (deflated q a) (S*r) = analyticOrderAt (deflated p a) r)) ∧
    (∀ r : ℝ, (s*r ∈ isolated q a ↔ r ∈ isolated p a) ∧
      (Hyperbolic q a (s*r) ↔ Hyperbolic p a r)) ∧ count q a = count p a

/-- The elementary reflection comparisons used in the open degree-three boundary. -/
def Reflection : Prop :=
  (∀ p : Pair, rescale (-1) p = (p.1, -p.2) ∧ signed (p.1, -p.2) 0 1 = signed p 0 (-1)) ∧
  (∀ d, HP d ≤ 2 * Hplus d + 1)

end
end SmalePugh.Support
end

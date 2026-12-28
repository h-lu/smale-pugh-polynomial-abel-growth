module

public import SmalePugh.Support.Weighted

/-!
# The real cluster cone, spread and sharp nonzero order (§9.2–9.3)

The closed propositions are obligations for the proof stage. No proof is imported for them.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace SmalePugh.Support.Cubic
@[expose] public section

open Polynomial

abbrev Tuple := Fin 8 → ℝ

def powerSum {𝕂 : Type} [CommRing 𝕂] (x : Fin 8 → 𝕂) (j : ℕ) := ∑ i, x i ^ j

def cone {𝕂 : Type} [CommRing 𝕂] (x : Fin 8 → 𝕂) : 𝕂 :=
  1250*powerSum x 3 - 375*powerSum x 1*powerSum x 2 + 7*powerSum x 1 ^ 3

def rootPoly {𝕂 : Type} [CommRing 𝕂] (x : Fin 8 → 𝕂) : Polynomial 𝕂 := ∏ i, (X-C (x i))

/-- No occurrence can be repeated more often than its actual analytic order. -/
def Entries {k : ℕ} (p : Pair) (r : Fin k → ℝ) : Prop :=
  ∀ i, r i ∈ realZeros p ∧ {j | r j = r i}.encard ≤ analyticOrderAt (D p) (r i)

def Distinct (p : Pair) (r : Tuple) : Prop :=
  Function.Injective r ∧ ∀ i, r i ≠ 0 ∧ r i ∈ realZeros p ∧ analyticOrderAt (D p) (r i) = 1

/-- The norm of the finite product is the largest absolute entry. -/
def relative (r : Tuple) : Tuple := fun i => r i / ‖r‖

def Cluster (p : ℕ → Pair) (r : ℕ → Tuple) : Prop :=
  (∀ n, NormalizedNoncenter (p n) ∧ Entries (p n) (r n) ∧ 0 < ‖r n‖) ∧
    Tendsto (fun n => ‖r n‖) atTop (𝓝 0)

def LimitTuple (x : Tuple) : Prop :=
  ∃ (p : ℕ → Pair) (r : ℕ → Tuple), Cluster p r ∧ Tendsto (relative ∘ r) atTop (𝓝 x)

def NewtonRelation : Prop :=
  (∀ x : Tuple, Relation (rootPoly x) ↔ cone x = 0) ∧
  (∀ x : Fin 8 → ℂ, let f := rootPoly x
    3750*(f.coeff 5 - 4/5*f.coeff 7*f.coeff 6 + 147/625*f.coeff 7^3) = -cone x)

def scaleMax (x : Adapt) (ε : ℝ) : ℝ :=
  max ε (max |x 3| (max (Real.sqrt |m 3 (x 0) (x 1) (x 2)|)
    (max (|m 2 (x 0) (x 1) (x 2)| ^ (1/4 : ℝ)) (|x 4| ^ (1/5 : ℝ)))))

/-- The actual largest root modulus is an admissible weight scale even when
some entries vanish or coincide. The limiting factor has value 5E/8. -/
def NecessaryScale : Prop :=
  ∀ (p : ℕ → Pair) (r : ℕ → Tuple) (ξ : Tuple), Cluster p r →
    Tendsto (relative ∘ r) atTop (𝓝 ξ) →
    ∃ (l : ℕ → ℕ) (x : ℕ → Adapt) (v : ℕ → Weights) (v₀ : Weights) (q σ C₀ : ℝ),
      StrictMono l ∧ q ≠ 0 ∧ σ ∈ signs ∧ 0 < C₀ ∧
      Tendsto x atTop (𝓝 (extremePoint q σ)) ∧ Tendsto v atTop (𝓝 v₀) ∧
      (∀ n, let δ := ‖r (l n)‖
        (x n).pair = p (l n) ∧ x n 0 ≠ 0 ∧ x n 4 ≠ 0 ∧
        scaleMax (x n) δ ≤ C₀*δ ∧ x n = scaled (x n 0) (x n 1) δ (v n) ∧
        m 3 (x n 0) (x n 1) (x n 2) = δ^2*v n 1) ∧
      (∃ (ρ : ℝ) (F : ℕ → ℂ → ℂ) (f : ℂ → ℂ), LimitOn ρ F f ∧
        f 0 = ((5*E q σ/8 : ℝ) : ℂ) ∧ ∀ᶠ n in atTop, ∀ z ∈ disc ρ,
          I (p (l n)) z = x n 4 * F n z * ∏ i, (z - r (l n) i)) ∧
      monic q σ v₀ = rootPoly ξ

/-- Simple nonzero configurations are dense even at coordinates equal to
zero or equal to one another. -/
def SmoothCone : Prop :=
  ∀ ξ : Tuple, ξ ≠ 0 → cone ξ = 0 →
    fderiv ℝ (fun x : Tuple => cone x) ξ ≠ 0 ∧
    ∀ V ∈ 𝓝 ξ, ∃ x ∈ V, cone x = 0 ∧ Function.Injective x ∧ (∀ i, x i ≠ 0) ∧
      ∃ v, rootPoly x = monic 1 1 v ∧ v 3 ≠ 0

/-- Theorem 9.1. Both directions, and rational attainment on the normalized
face including full-domain exclusion of other nonzero real solutions. -/
def ClusterCone : Prop :=
  (∀ ξ : Tuple, LimitTuple ξ ↔ ‖ξ‖ = 1 ∧ cone ξ = 0) ∧
  (∀ ξ : Tuple, ‖ξ‖ = 1 → cone ξ = 0 →
    ∃ (p : ℕ → Pair) (r : ℕ → Tuple), Cluster p r ∧ Tendsto (relative ∘ r) atTop (𝓝 ξ) ∧
      ∀ n, RationalCubics (p n) ∧ Distinct (p n) (r n) ∧ count (p n) (-1) = 9) ∧
  (∀ k : ℕ, k ≤ 8 → ∀ ε : ℝ, 0 < ε → ∃ p : Pair, NormalizedNoncenter p ∧ RationalCubics p ∧
    Realizes p (-1) k (8-k) ∧ ∀ z ∈ realZeros p, z ≠ 0 ∧ |z| < ε)

def spreadPoly (t : ℝ) := 21*t^3-59*t^2-38*t-172
def OneSide (r : Tuple) := ∃ σ ∈ signs, ∀ i, 0 < σ*r i
def spread (r : Tuple) := ‖r‖ / Finset.univ.inf' Finset.univ_nonempty (fun i => |r i|)

/-- The liminf bound in eventual form, valid also for unbounded ratios. -/
def Separation (τ : ℝ) : Prop :=
  (∀ (p : ℕ → Pair) (r : ℕ → Tuple), Cluster p r → (∀ n, OneSide (r n)) →
    ∀ t : ℝ, t < τ → ∀ᶠ n in atTop, t < spread (r n)) ∧
  ∃ (p : ℕ → Pair) (r : ℕ → Tuple), Cluster p r ∧
    (∀ n, OneSide (r n) ∧ Distinct (p n) (r n)) ∧ Tendsto (spread ∘ r) atTop (𝓝 τ)

def sevenTaylor (v : Weights) : Weights :=
  fun i => ((monic 1 1 v).comp (X+1)).coeff i

/-- Transversality of the seven equations solved before normalization. -/
def SevenJacobian : Prop :=
  ∀ τ ∈ Ioo (3 : ℝ) 4, spreadPoly τ = 0 →
    deriv spreadPoly τ ≠ 0 ∧ ∃ v : Weights, monic 1 1 v = (X-1)^7*(X-C τ) ∧
      N 1*v 3/E 1 1 = -(38778*τ^2-32083*τ+74097)/54880 ∧ v 3 ≠ 0 ∧
      sevenTaylor v = 0 ∧ Function.Bijective (fderiv ℝ sevenTaylor v)

/-- Corollary 9.3, including attainment by an actual root of order seven. -/
def Seven : Prop :=
  (∃ τ ∈ Ioo (3 : ℝ) 4, (∀ t : ℝ, 0 < t → (spreadPoly t = 0 ↔ t = τ)) ∧ Separation τ) ∧
  (∃ ρ : ℝ, 0 < ρ ∧ ∀ p, NormalizedNoncenter p → ∀ z ∈ realZeros p,
    z ≠ 0 → |z| ≤ ρ → analyticOrderAt (D p) z ≤ 7) ∧
  ∀ ε : ℝ, 0 < ε → ∃ p, NormalizedNoncenter p ∧ ∃ r ∈ realZeros p, ∃ z ∈ realZeros p,
    0 < r*z ∧ |r| < ε ∧ |z| < ε ∧ analyticOrderAt (D p) r = 7 ∧ analyticOrderAt (D p) z = 1

end
end SmalePugh.Support.Cubic
end

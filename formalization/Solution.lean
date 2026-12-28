module

public import SmalePugh.Definitions
import SmalePugh.Proof.Uniformity
import SmalePugh.Proof.CompressedCircuit
import SmalePugh.Proof.SmallDegrees
import SmalePugh.Proof.NineLocal
import SmalePugh.Proof.SecondPrescription
import SmalePugh.Proof.ScaleDegrees

/-!
# Polynomial Abel equations — verified Solution signatures

All six frozen goals have proofs. This module imports the mathematical vocabulary
and proof modules; the comparison-only placeholders remain in Challenge.lean.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped Topology
namespace SmalePugh
public section

/-- Theorem 1.1. All three comparisons are unconditional, even at infinity. -/
theorem theorem11 :
    (∀ r d : ℕ, 2 ≤ r → d ≤ 2 * r + 1 → HP d + ↑(r - 2) ≤ Hpl (r + 3)) ∧
    (∀ r d : ℕ, 2 ≤ r → d ≤ 2 * r - 1 → Hplus d + ↑(r - 1) ≤ Hpl (r + 2)) ∧
    (∀ d : ℕ, 1 ≤ d → HP d + 1 ≤ Hpl (compressionDegree d + 3)) := by
  exact ⟨Proof.Lens.comparison, Proof.Lens.positive_comparison, Proof.Compress.comparison⟩

/-- Corollary 1.2. Under (P), each finite degree gives a finite, attained supremum. -/
theorem corollary12 (hP : PlanarUniformity) :
    ∀ d : ℕ, HP d < ⊤ ∧ ∃ p : Pair, DegreeLE p d ∧ count p 0 = HP d := by
  intro d
  obtain ⟨B,hB⟩ := hP (d*3+17) (by omega)
  apply Proof.bounded_attained d (B+B)
  intro p hd
  rw [Nat.cast_add]
  exact (Proof.count_le_HP hd).trans ((Proof.Oval.comparison d).trans (add_le_add hB hB))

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
  exact Proof.Second.prescriptions

/-- Theorem 1.4. The degree threshold precedes both radii. All four counts
hold for the same normalized pair. The ceiling expresses the non-strict bound. -/
theorem theorem14 :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
    ∀ r R : ℝ, 0 < r → r < R →
    ∃ p : Pair, DegreeLE p d ∧ Normalized p ∧ ∀ σ ∈ ({1, -1} : Set ℝ),
      (⌈2 * (d : ℝ) - C * Real.sqrt d⌉₊ : ℕ∞) ≤ (small p σ r).encard ∧
      growth c d < (large p σ R).encard := by
  exact Proof.Scales.two_scales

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
  exact ⟨fun k hk => Proof.Weight.unit_rational_split k (8-k) (by omega),
    Proof.Sample.linear_bound, Proof.Weight.local_cubic⟩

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
  exact Proof.Match.neighborhood

end
end SmalePugh
end

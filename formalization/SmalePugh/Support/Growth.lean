module

public import SmalePugh.Support.Matching

/-!
# Persistence, the extra rational graph and growth at formula size n (§3.4)

The closed propositions are obligations for the proof stage. No proof is imported for them.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace SmalePugh.Support.Growth
@[expose] public section

open Polynomial

def varied (P g : Polynomial ℝ) (s : ℝ) : Polynomial ℝ :=
  P + C s * X * (1-X) * g

def test (g P : Polynomial ℝ) : ℝ := ∫ t in (0 : ℝ)..1, g.eval t / P.eval t

/-- The reference 1/P is a solution. The variation keeps both endpoints fixed. -/
def ExtraGraph : Prop :=
  ∀ (g P : Polynomial ℝ), ChangesSign g → PositiveLoop P →
    let p := RationalPair g P
    let z := (P.eval 0)⁻¹
    RationalGraph p z ∧ (∀ t ∈ Icc (0 : ℝ) 1, path p 0 z t = (P.eval t)⁻¹) ∧
    HasDerivAt (ret p 0) (Real.exp (-test g P)) z ∧
    let v := -(∫ t in (0 : ℝ)..1, t*(1-t)*g.eval t ^ 2/P.eval t ^ 2)
    HasDerivAt (fun s => test g (varied P g s)) v 0 ∧ v < 0 ∧
    ∀ N : ℕ, ↑N ≤ (below p z).encard → ↑N ≤ (branch p (-1)).encard →
      ∀ᶠ s in 𝓝[≠] (0 : ℝ), let Q := varied P g s
        let q := RationalPair g Q
        PositiveLoop Q ∧ Q.eval 0 = P.eval 0 ∧ Q.natDegree ≤ max P.natDegree (g.natDegree+2) ∧
        z ∈ branch q 1 ∧ RationalGraph q z ∧
        ↑N ≤ (below q z).encard ∧ ↑N ≤ (branch q (-1)).encard

/-- The formula-size intermediate, before converting n to the final degree.
The overhead M may depend on the fixed coefficient. -/
def AtLength : Prop :=
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ g : Polynomial ℝ, ChangesSign g →
  ∃ M : ℝ, 0 < M ∧ ∀ᶠ n : ℕ in atTop, let D₀ := M * Real.exp (C₀ * cost n)
    let N := (↑(2^n-1 : ℕ) : ℕ∞)
    (∃ B : Polynomial ℝ, B.natDegree ≤ D₀ ∧ (∫ t in (0 : ℝ)..1, B.eval t) = 0 ∧
      0 ∈ isolated (g,B) 0 ∧ ∀ σ ∈ signs, N ≤ (branch (g,B) σ).encard) ∧
    ∃ P : Polynomial ℝ, PositiveLoop P ∧ let p := RationalPair g P
      let z := (P.eval 0)⁻¹
      p.1.natDegree ≤ D₀ ∧ 0 ∈ isolated p 0 ∧ z ∈ branch p 1 ∧ RationalGraph p z ∧
      N ≤ (below p z).encard ∧ N ≤ (branch p (-1)).encard

end
end SmalePugh.Support.Growth
end

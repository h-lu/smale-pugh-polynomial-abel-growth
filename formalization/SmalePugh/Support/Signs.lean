module

public import SmalePugh.Support.Core

/-!
# One weak sign and the odd coefficient (§§3.1 and 3.5)

The closed propositions are obligations for the proof stage. No proof is imported for them.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace SmalePugh.Support.Growth
@[expose] public section

def WeakSign (g : Polynomial ℝ) : Prop :=
  ∃ σ ∈ signs, ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ σ * g.eval t

/-- Fix A when first is true, and B otherwise. -/
def prescribe (first : Bool) (g f : Polynomial ℝ) : Pair :=
  if first then (g,f) else (f,g)

def FixedMaximum (first : Bool) (g : Polynomial ℝ) (d N : ℕ) : Prop :=
  (∀ f : Polynomial ℝ, f.natDegree ≤ d → count (prescribe first g f) 0 ≤ N) ∧
  ∃ f : Polynomial ℝ, f.natDegree ≤ d ∧ count (prescribe first g f) 0 = N

/-- Both reciprocal equations and both versions of the multiplier at closure. -/
def ReciprocalTests : Prop :=
  ∀ p : Pair, ∀ σ ∈ signs, ∀ r ∈ closed p 0, 0 < σ*r →
    let v := fun t => (path p 0 r t)⁻¹
    let u := fun t => v t ^ 2
    (∀ t ∈ Icc (0 : ℝ) 1, 0 < σ*v t) ∧
    Follows (fun t w => -p.2.eval t - p.1.eval t / w) 0 1 (v 0) v ∧
    Follows (fun t w => -2 * p.1.eval t - 2*σ*p.2.eval t*Real.sqrt w) 0 1 (u 0) u ∧
    deriv (ret p 0) r = Real.exp (∫ t in (0 : ℝ)..1, p.1.eval t / v t ^ 2) ∧
    deriv (ret p 0) r = Real.exp (∫ t in (0 : ℝ)..1, -σ*p.2.eval t / Real.sqrt (u t))

/-- Proposition 3.1. The fixed-zero maximum counts the origin in a noncenter. -/
def OneSign : Prop :=
  ∀ first : Bool,
    (∀ g : Polynomial ℝ, g ≠ 0 → WeakSign g →
      (∀ f : Polynomial ℝ, let p := prescribe first g f
        {r ∈ closed p 0 | r ≠ 0}.encard ≤ 1 ∧
        ∀ r ∈ closed p 0, r ≠ 0 → Hyperbolic p 0 r) ∧
      (∀ d : ℕ, g.natDegree ≤ d → FixedMaximum first g d 2) ∧
      count (prescribe first g (-g)) 0 = 2 ∧ Hyperbolic (prescribe first g (-g)) 0 1) ∧
    ∀ d : ℕ, FixedMaximum first 0 d 1

def evenPart (f : Polynomial ℝ) (t : ℝ) : ℝ := (f.eval t + f.eval (-t)) / 2

/-- Includes constant sign, identically zero and tangential zeros anywhere. -/
def OneChange (E : ℝ → ℝ) : Prop :=
  ∃ a ∈ Icc (0 : ℝ) 1, ∃ σ ∈ signs,
    (∀ t ∈ Ioo 0 a, 0 ≤ σ*E t) ∧ ∀ t ∈ Ioo a 1, σ*E t ≤ 0

/-- Proposition 3.5 is on symmetric time. The variable coefficient need have
no degree bound for the upper estimate. -/
def OddCoefficient : Prop :=
  ∀ g : Polynomial ℝ, g ≠ 0 → (∀ t, g.eval (-t) = -g.eval t) → WeakSign g →
    ∀ first : Bool, let N : ℕ := if first then 3 else 2
      (∀ f : Polynomial ℝ, OneChange (evenPart f) →
        let p := prescribe first g f
        count p (-1) ≤ N ∧
        (∀ r ∈ isolated p (-1), r ≠ 0 → Hyperbolic p (-1) r) ∧
        (evenPart f = 0 → Center p (-1))) ∧
      ∃ f : Polynomial ℝ, f.natDegree = 2 ∧ OneChange (evenPart f) ∧
        count (prescribe first g f) (-1) = N

end
end SmalePugh.Support.Growth
end

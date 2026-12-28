module

public import SmalePugh.Support.Boundary

/-!
# Combined counts on both signs and outer attainment (§10.2–10.3)

The closed propositions are obligations for the proof stage. No proof is imported for them.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace SmalePugh.Support.Cubic.Boundary
@[expose] public section

open Kernels

def lastCritical (f : ℝ → ℝ) (T y : ℝ) : Prop :=
  y ∈ Ioo 0 T ∧ deriv f y = 0 ∧ ∀ z ∈ Ioo y T, deriv f z ≠ 0

/-- The one- and two-critical-point sign tests, with repeated roots counted
as often as their analytic orders. The point y = 0 is excluded. -/
def LastValue : Prop :=
  ∀ (T : ℝ) (f : ℝ → ℝ), 0 < T → AnalyticOnNhd ℝ f (Icc 0 T) →
    2 ≤ zeros f (Ioo 0 T) →
    (zeros (deriv f) (Ioo 0 T) ≤ 1 → f T ≠ 0 → deriv f T ≠ 0 → 0 < f T * deriv f T) ∧
    (zeros (deriv f) (Ioo 0 T) ≤ 2 → 0 < f T → 0 < deriv f T →
      ∃ y, lastCritical f T y ∧ f y ≤ 0)

/-- A finite critical point may tend to the endpoint. Count zeros of the
divided derivative on the *closed* limit interval. -/
def CriticalTransfer : Prop :=
  ∀ x α v, Approach x α v → v ≠ 0 → ∀ T : ℝ, 0 < T → ∀ V S, Shooting T V S →
    ∀ K, Continues basis K → ∀ σ ∈ signs, ∀ᶠ n in atTop,
      zeros (deriv (M S x σ n)) (Ioo 0 T) ≤ zeros (H K v) (Icc 0 T)

/-- If the limit has two critical points, the last positive critical point
of either branch, whenever present along a sequence, converges to the same y₂.
The case y₁ = y₂ = 0 is included. -/
def LastConvergence : Prop :=
  ∀ x α v, Approach x α v → v ≠ 0 → ∀ T : ℝ, 0 < T → ∀ V S, Shooting T V S →
    ∀ K, Continues basis K → ∀ a b, TwoZeros (H K v) a b → b < T →
      ∀ σ ∈ signs, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        ∀ y, lastCritical (M S x σ n) T y → |y-b| < ε

/-- Normalize the signs to share the derivative limit for β ≠ 0. -/
def oriented (S : Shoots) (x : ℕ → Adapt) (v : Three) (σ : ℝ) (n : ℕ) (y : ℝ) :=
  (if 0 < v 0 then σ else -σ) * Real.sqrt 2 * M S x σ n y / delta (x n)

def OrientedEndpoints : Prop :=
  ∀ x α v, Approach x α v → v 0 ≠ 0 → ∀ᶠ T : ℝ in atTop, ∀ V S, Shooting T V S →
    ∀ᶠ n in atTop, ∀ σ ∈ signs,
      0 < oriented S x v σ n T ∧ 0 < deriv (oriented S x v σ n) T ∧
      zeros (oriented S x v σ n) (Ioo 0 T) ≤ 3

def outer (S : Shoots) (x : ℕ → Adapt) (T σ : ℝ) (n : ℕ) :=
  zeros (M S x σ n) (Ioo 0 T)

/-- Joint outer counts. A nonzero limiting mean permits three on one sign
but a total of at most four. No uniformity in T is presupposed. -/
def Combined : Prop :=
  ∀ x α v, Approach x α v → ∀ᶠ T : ℝ in atTop, ∀ V S, Shooting T V S →
    ∀ᶠ n in atTop, let u := outer S x T 1 n
      let w := outer S x T (-1) n
      (v = 0 → u+w = 0) ∧
      (v 0 ≠ 0 → u ≤ 3 ∧ w ≤ 3 ∧ u+w ≤ 4) ∧
      (v 0 = 0 → α ≠ 0 → u ≤ 2 ∧ w ≤ 2 ∧ u+w ≤ 3) ∧
      (v 0 = 0 → α = 0 → v 1 ≠ 0 → u ≤ 1 ∧ w ≤ 1) ∧
      (v 0 = 0 → α = 0 → v 1 = 0 → u+w = 0)

/-- Only the pure L' direction can escape the bound four. There the count
in the real part of the inner disc is even by complex conjugation. -/
def SequenceAlternative : Prop :=
  ∀ x α v, Approach x α v → ∀ r₀ : ℝ, 0 < r₀ → ∀ᶠ n in atTop,
    let p := (x n).pair
    (α ≠ 0 ∨ v 0 ≠ 0 ∨ v 1 ≠ 0 → mass p ≤ 4) ∧
    (α = 0 → v 0 = 0 → v 1 = 0 →
      (∃ j : ℕ, j ≤ 4 ∧ mass p = ↑(2*j)) ∧ ∀ r ∈ realZeros p, |r| < r₀)

def outerPair (v : Three) (ε : ℝ) : Pair :=
  (Qstar.derivative,Polynomial.C ε*numer v)

/-- Any two distinct positive limiting reciprocal values can be prescribed.
Both signs are attained together at each of them. -/
def PrescribeFour : Prop :=
  ∀ r₀ y₁ y₂ : ℝ, 0 < r₀ → 0 < y₁ → y₁ < y₂ → y₂ < Real.sqrt 2/r₀ →
    ∃ v : Three, v 0 = 1 ∧ (∀ y ∈ ({y₁,y₂} : Set ℝ),
      F (numer v) y = 0 ∧ deriv (F (numer v)) y ≠ 0) ∧
      ∀ δ : ℝ, 0 < δ → ∀ᶠ ε in 𝓝[>] (0 : ℝ), let p := outerPair v ε
        FourOutside p r₀ ∧ Realizes p (-1) 2 2 ∧ (∀ z ∈ realZeros p, r₀ < |z|) ∧
        ∀ σ ∈ signs, ∀ y ∈ ({y₁,y₂} : Set ℝ),
          ∃ z ∈ realZeros p, 0 < σ*z ∧ |z-initial σ y| < δ

def RationalOutside : Prop :=
  ∀ r₀ : ℝ, 0 < r₀ → ∀ V ∈ 𝓝 base, ∃ u ∈ V, let p := pair u
    RationalCubics p ∧ Realizes p (-1) 2 2 ∧ FourOutside p r₀ ∧
      ∀ z ∈ realZeros p, r₀ < |z|

end
end SmalePugh.Support.Cubic.Boundary
end

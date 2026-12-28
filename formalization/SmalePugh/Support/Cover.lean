module

public import SmalePugh.Support.OneSide

/-!
# Analytic and arithmetic obligations for the one-sided count (supplement §2.4)

The closed propositions are obligations for the proof stage. No proof is imported for them.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace SmalePugh.Support.Supplement.OneSide
@[expose] public section

open Polynomial

def region : Set ℂ :=
  {a | |a.im| < Real.pi/2 ∨ |a.im| < Real.exp a.re}

/-- Extension of the prescribed real inverse to both parts of (region). -/
def Holomorphic : Prop :=
  ∃ y : ℂ → ℂ, AnalyticOnNhd ℂ y region ∧
    (∀ a : ℝ, y a = (Y a : ℂ)) ∧
    ∀ a ∈ region, 0 < (y a).re ∧ y a + Complex.log (y a) = a ∧
      ‖(1-Complex.exp (-y a))/y a‖ ≤ 1 ∧ ‖(1+y a)⁻¹‖ ≤ 1

/-- One-based indexing as in evidence/oneside-domain.txt. -/
def size (wide : Bool) : ℕ := if wide then 91 else 134
def middle (wide : Bool) (i : ℕ) : ℝ :=
  if wide then 128*(17/15 : ℝ)^(i-1) else (i : ℝ)-29/2
def width (wide : Bool) (c : ℝ) : ℝ := if wide then c/16 else 1/2
def panel (wide : Bool) (i : ℕ) : Set ℝ :=
  let c := middle wide i
  Icc (c-width wide c) (c+width wide c)

def crossed (wide : Bool) : Set ℕ :=
  if wide then {2,19} else {2,16,41,59,64,87}
def rising (wide : Bool) : Set ℕ := if wide then {19} else {16,59,87}
def margin : ℝ := 1/10^18
def spaceError (wide : Bool) : ℝ :=
  let r : ℝ := if wide then 1/4 else 1/3
  12*r^25/(1-r)
def timeError : ℝ := 48/(4^28*(1-1/4))

/-- Exactness through degree 27 and positive weights. -/
def Gauss (u w : Fin 14 → ℝ) : Prop :=
  (∀ j, u j ∈ Ioo (-1 : ℝ) 1 ∧ 0 < w j) ∧
  ∀ g : Polynomial ℝ, g.natDegree ≤ 27 →
    (∑ j, w j*g.eval (u j)) = ∫ t in (-1 : ℝ)..1, g.eval t

/-- Sufficient conditions on the time subdivision, including the large-panel radius. -/
def Mesh (wide : Bool) (c : ℝ) (n : ℕ) (a : ℕ → ℝ) : Prop :=
  a 0 = -1 ∧ a n = 1 ∧
  ∀ j : ℕ, j < n → let m := (a (j+1)+a j)/2
    let l := (a (j+1)-a j)/2
    let g := P.comp (C m + C (4*l)*X)
    0 < l ∧ 4*l ≤ 1/4 ∧ (∑ k ∈ Finset.range 4, |g.coeff (k+1)|) ≤
      (if wide then c/8 else 3/4)

/-- Only the M integral is discretized, after separating the exponential term. -/
def FQ (u w : Fin 14 → ℝ) (n : ℕ) (a : ℕ → ℝ) (s : ℝ) : ℝ :=
  level - expMoment * Real.exp (-s) -
  ∑ j ∈ Finset.range n, let m := (a (j+1)+a j)/2
    let l := (a (j+1)-a j)/2
    ∑ k, let t := m+l*u k
      l*w k*h.eval t*M (s-P.eval t)

/-- Taylor polynomial in the scaled variable. Apply to F and to its physical derivative. -/
def T (c v : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range 25, iteratedDeriv j f c*(v*x)^j/(j.factorial : ℝ)

/-- Analytic estimates, universal over admissible positive quadrature rules and meshes. -/
def Errors : Prop :=
  ∀ wide, ∀ i ∈ Icc 1 (size wide), let c := middle wide i
    let v := width wide c
    (∃ g : ℂ → ℂ, let d := Metric.closedBall (c : ℂ) (if wide then c/4 else 3/2)
      AnalyticOnNhd ℂ g d ∧ (∀ z ∈ d, ‖g z‖ ≤ 12 ∧ ‖deriv g z‖ ≤ 12) ∧
      (∀ s : ℝ, (s : ℂ) ∈ d → g s = (F s : ℂ))) ∧
    ∀ u w, Gauss u w → ∀ n a, Mesh wide c n a →
      ∀ j ∈ Icc 0 1, ∀ x ∈ Icc (-1 : ℝ) 1,
        |iteratedDeriv j F (c+v*x)-T c v (iteratedDeriv j F) x| ≤ spaceError wide ∧
        |T c v (iteratedDeriv j F) x-T c v (iteratedDeriv j (FQ u w n a)) x| ≤ timeError

def strong (g : ℝ → ℝ) (δ : ℝ) : Prop :=
  ∃ σ ∈ signs, ∀ x ∈ Icc (-1 : ℝ) 1, δ < σ*g x

/-- Both endpoint signs count for a derivative test. A crossing is recorded only there. -/
def Accepted (wide : Bool) (i : ℕ) (testD : Prop) (u w : Fin 14 → ℝ) : Prop :=
  let c := middle wide i
  let v := width wide c
  let δ := margin + spaceError wide + timeError
  ∃ n a, Mesh wide c n a ∧
    let g := T c v (FQ u w n a)
    let h₁ := T c v (deriv (FQ u w n a))
    (¬ testD → strong g δ ∧ i ∉ crossed wide) ∧
    (testD → strong h₁ δ ∧ δ < |g (-1)| ∧ δ < |g 1| ∧
      (i ∈ crossed wide ↔ g (-1)*g 1 < 0) ∧
      (i ∈ crossed wide → (i ∈ rising wide ↔ 0 < g 1)))

/-- Check the table on the two original, unsubdivided lists. -/
def Table : Prop :=
  ∃ u w, Gauss u w ∧ ∀ wide, ∃ tests : Set ℕ,
    tests ⊆ Icc 1 (size wide) ∧ tests.encard = (if wide then 3 else 8) ∧
    (Icc 1 (size wide) \ tests).encard = (if wide then 88 else 126) ∧
    ∀ i ∈ Icc 1 (size wide), Accepted wide i (i ∈ tests) u w

/-- Complete coverage and simple zeros of the actual divided shot. -/
def Coverage : Prop :=
  Icc (-14 : ℝ) (10^7) ⊆ ⋃ wide, ⋃ i ∈ Icc 1 (size wide), panel wide i ∧
  (∀ wide, ∀ i ∈ Icc 1 (size wide),
    (i ∈ crossed wide → ∃! s, s ∈ panel wide i ∧ divided s = 0) ∧
    (∀ s ∈ panel wide i, divided s = 0 → i ∈ crossed wide ∧
      deriv divided s ≠ 0 ∧ (0 < deriv divided s ↔ i ∈ rising wide))) ∧
  {s ∈ Ici (-14 : ℝ) | divided s = 0}.encard = 8

/-- Entire-domain count and its reflection, with the original trajectory constraint. -/
def Count : Prop :=
  RationalCubics examplePair ∧ Realizes examplePair (-1) 0 8 ∧
  analyticOrderAt (displacement examplePair (-1)) (0 : ℝ) = 2 ∧
  (∀ r ∈ closed examplePair (-1), r ≠ 0 →
    ∀ t ∈ Icc (-1 : ℝ) 1, path examplePair (-1) r t ∈ Ioo (-1 : ℝ) 0) ∧
  Realizes (examplePair.1,-B) (-1) 8 0

end
end SmalePugh.Support.Supplement.OneSide
end

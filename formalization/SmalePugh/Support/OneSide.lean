module

public import SmalePugh.Support.Core
public import Mathlib.Algebra.Polynomial.Derivative

/-!
# Second supplementary cubic, branch exclusion and exact change of state (supplement §2)

The closed propositions are obligations for the proof stage. No proof is imported for them.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace SmalePugh.Support.Supplement.OneSide
@[expose] public section

open Polynomial

def p : ℝ := 0.1253713387065110359909403346315826878781
def ε : ℝ := 1/10^120
def level : ℝ := 3/10^6
def P : Polynomial ℝ := (1-X^2)*(20-15*X+135*X^2)
def h : Polynomial ℝ := X^2 + C p*X - C (1657/5000)
def B : Polynomial ℝ := -(derivative P) + C (ε*level/2)
def examplePair : Pair := (B + C ε*h, B)
def β : ℝ := 2*(1/3-1657/5000)
def expMoment : ℝ := ∫ t in (-1 : ℝ)..1, h.eval t * Real.exp (P.eval t)
def moment (j : ℕ) : ℝ := ∫ t in (-1 : ℝ)..1, h.eval t * (70-P.eval t)^j
def approx : ℝ :=
  ∑ j ∈ Finset.range 361, (∫ t in (-1 : ℝ)..1, h.eval t*P.eval t^j) / (j.factorial : ℝ)

/-- Exact Taylor sum through degree 360 and the finite signed moments. -/
def Arithmetic : Prop :=
  -11/10^9 < approx-1/10^103 ∧ approx+1/10^103 < -9/10^9 ∧
  4*(69 : ℝ)^361 / ((Nat.factorial 361 : ℝ)*(1-69/362)) < 1/10^103 ∧
  (∀ j : ℕ, j < 100 → 0 < moment j) ∧ 4*(61/66 : ℝ)^100 < 1/200

/-- Taylor remainder, tail of the moment sequence and Laplace signs. -/
def Signs : Prop :=
  (∀ t ∈ Icc (-1 : ℝ) 1, 0 ≤ P.eval t ∧ P.eval t < 69 ∧ |h.eval t| < 2) ∧
  |expMoment-approx| < 1/10^103 ∧ -11/10^9 < expMoment ∧ expMoment < -9/10^9 ∧
  (∫ t in (-1 : ℝ)..1, h.eval t) = β ∧
  (∀ j : ℕ, 100 ≤ j → 66^j/200-4*61^j ≤ moment j ∧ 0 < moment j) ∧
  ∀ a : ℝ, 0 ≤ a → 0 < ∫ t in (-1 : ℝ)..1, h.eval t * Real.exp (-a*P.eval t)

def w (r t : ℝ) : ℝ := 1+(path examplePair (-1) r t)⁻¹
def U (r t : ℝ) : ℝ := w r t * Real.exp (P.eval t-w r t)
def posS (r t : ℝ) : ℝ := -1-Real.log (U r t)

/-- Reciprocal branch w > 1. -/
def f (q : ℝ) : ℝ :=
  open Classical in
  if H : ∃ v : ℝ, 1 < v ∧ v-1-Real.log v = q then H.choose⁻¹ else 0

/-- The inverse on w ≤ 1, in particular on the negative half line. -/
def W (z : ℝ) : ℝ :=
  open Classical in
  if H : ∃ v : ℝ, v ≤ 1 ∧ v*Real.exp (-v) = z then H.choose else 0

def G (u : ℝ) : ℝ := level*u +
  ∫ t in (-1 : ℝ)..1, h.eval t * Real.exp (P.eval t-W (u * Real.exp (-P.eval t)))

/-- Exact coordinate equation with matching endpoint conversions on the correct branch. -/
def Conversion : Prop :=
  ∀ r ∈ realDomain examplePair, r ≠ 0 →
    Follows (fun t u => ε*(level*u/2+h.eval t * Real.exp (P.eval t-w r t)))
      (-1) 1 (U r (-1)) (U r) ∧
    (r ∈ closed examplePair (-1) ↔ U r (-1) = U r 1) ∧
    (∀ t ∈ Icc (-1 : ℝ) 1, (1 < w r t ↔ 0 < r) ∧ (w r t < 1 ↔ r < 0))

/-- Complete monotonicity and exclusion of the whole positive branch. -/
def Positive : Prop :=
  (∀ q : ℝ, 0 < q → AnalyticAt ℝ f q ∧ f q ∈ Ioo (0 : ℝ) 1 ∧
    (f q)⁻¹-1-Real.log ((f q)⁻¹) = q ∧
    (∀ j : ℕ, 0 < (-1:ℝ)^j * iteratedDeriv j f q) ∧
    0 < ∫ t in (-1 : ℝ)..1, h.eval t * f (q+P.eval t)) ∧
  ∀ r ∈ realDomain examplePair, 0 < r → let q := posS r (-1)
    0 < q ∧
    Follows (fun t _ => -ε*(level/2+h.eval t/w r t)) (-1) 1 q (posS r) ∧
    (∀ t ∈ Icc (-1 : ℝ) 1, |posS r t-q| ≤ 5*ε) ∧
    |∫ t in (-1 : ℝ)..1, h.eval t * ((w r t)⁻¹-f (q+P.eval t))| < level ∧
    r ∉ closed examplePair (-1)

/-- Inverse on the lower branch, the two bounds for G and exclusion including U₀ = 0. -/
def NearConstant : Prop :=
  (∀ v : ℝ, v ≤ 1 → W (v * Real.exp (-v)) = v) ∧
  (∀ u ∈ Ico (0 : ℝ) (Real.exp (-1)), G u ≤ expMoment+(level-β)*u ∧ G u ≤ expMoment) ∧
  (∀ u ∈ Ico (-Real.exp (-14)) 0,
    G u ≤ expMoment+(level-β)*u+2*u^2 ∧ G u < -4/10^9) ∧
  ∀ r ∈ realDomain examplePair, r < 0 → -Real.exp (-14) ≤ U r (-1) →
    let u := U r (-1)
    u < Real.exp (-1) ∧ (∀ t ∈ Icc (-1 : ℝ) 1, |U r t-u| ≤ 10^32*ε) ∧
    |(U r 1-u)/ε-G u| < 1/10^11 ∧ r ∉ closed examplePair (-1)

/-- Inverse of y + log y on the strictly positive branch. -/
def Y (a : ℝ) : ℝ :=
  open Classical in
  if H : ∃ y : ℝ, 0 < y ∧ y+Real.log y = a then H.choose else 0

def K (a : ℝ) : ℝ := (Y a)⁻¹
def M (a : ℝ) : ℝ := (1-Real.exp (-Y a))/Y a
def z (a : ℝ) : ℝ := (1+Y a)⁻¹
def F (s : ℝ) : ℝ := level - ∫ t in (-1 : ℝ)..1, h.eval t * K (s-P.eval t)
def initial (s : ℝ) : ℝ := -1/(1+Y s)
def S (s t : ℝ) : ℝ := Real.log (-U (initial s) t)
def divided (s : ℝ) : ℝ := (S s 1-s)/ε

/-- Real kernel identities and the unbounded right tail. -/
def Kernel : Prop :=
  (∀ a : ℝ, 0 < Y a ∧ Y a+Real.log (Y a) = a ∧
    (∀ y : ℝ, 0 < y → y+Real.log y = a → y = Y a) ∧
    HasDerivAt K (-(K a)^2/(1+K a)) a ∧ |iteratedDeriv 2 K a| ≤ K a ∧
    HasDerivAt M (-M a+z a) a ∧ HasDerivAt z ((z a)^3-(z a)^2) a) ∧
  (∀ s : ℝ, F s = level - expMoment*Real.exp (-s) -
    ∫ t in (-1 : ℝ)..1, h.eval t * M (s-P.eval t)) ∧
  ∀ s : ℝ, 10^7 ≤ s → level-12/s ≤ F s ∧ 1/10^6 < F s

/-- Existence throughout the last branch, uniform first variation and transfer of roots. -/
def LastBranch : Prop :=
  (∀ r ∈ realDomain examplePair, r < 0 → U r (-1) < -Real.exp (-14) →
    ∃! s : ℝ, -14 < s ∧ initial s = r) ∧
  ∀ s : ℝ, -14 ≤ s → let r := initial s
    r ∈ realDomain examplePair ∧
    Follows (fun t a => ε*(level/2-h.eval t*K (a-P.eval t))) (-1) 1 s (S s) ∧
    (∀ t ∈ Icc (-1 : ℝ) 1,
      path examplePair (-1) r t ∈ Ioo (-1 : ℝ) 0 ∧
      |S s t-s| ≤ 2*ε*10^38 ∧ |deriv (fun a => S a t) s-1| ≤ 4*ε*10^38) ∧
    AnalyticAt ℝ divided s ∧ |divided s-F s| < 1/10^40 ∧
    |deriv divided s-deriv F s| < 1/10^40 ∧
    (r ∈ closed examplePair (-1) ↔ divided s = 0) ∧
    (Hyperbolic examplePair (-1) r ↔ divided s = 0 ∧ deriv divided s ≠ 0)

end
end SmalePugh.Support.Supplement.OneSide
end

module

public import SmalePugh.Support.Core
public import Mathlib.Algebra.Polynomial.Derivative

/-!
# First supplementary cubic, four graphs of each sign (supplement §1)

The closed propositions are obligations for the proof stage. No proof is imported for them.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace SmalePugh.Support.Supplement.Four
@[expose] public section

open Polynomial

def p : ℝ := 0.13790188337
def R : ℝ := -2.6583945873
def k : ℝ := -0.14285653287
def β : ℝ := 0.000000001587
def ε : ℝ := 1/10^32
def M : ℝ := 5/2

def P : Polynomial ℝ := (1-X^2)*(X + C p + C R*(X^2-C k))
def b : Polynomial ℝ := C (2*(1+k))*X - 4*X^3 + C β
def examplePair : Pair := (derivative P, C ε*b)
def D₀ (t : ℝ) : ℝ := 1+2*P.eval t/M
def m (n : ℕ) : ℝ := ∫ t in (-1 : ℝ)..1, b.eval t * D₀ t ^ n
def c (n : ℕ) : ℝ :=
  ∏ i ∈ Finset.range n, (2*((i : ℝ)+1)-3)/(2*((i : ℝ)+1))

def F (q : ℝ) : ℝ := ∫ t in (-1 : ℝ)..1, b.eval t * Real.sqrt (1-q*D₀ t)
def node (j : ℕ) : ℝ := 5/(5+2*(j : ℝ)^2)
def qOf (r : ℝ) : ℝ := M/(r⁻¹^2+M)
def initial (σ q : ℝ) : ℝ := σ / Real.sqrt (M*(q⁻¹-1))
def W (r t : ℝ) : ℝ :=
  ((path examplePair (-1) r t)⁻¹^2 + 2*P.eval t - r⁻¹^2)/(r⁻¹^2+M)
def J (σ q : ℝ) : ℝ :=
  ∫ t in (-1 : ℝ)..1, b.eval t * Real.sqrt (1-q*D₀ t+W (initial σ q) t)

/-- The rational part of (four), including the five error margins. -/
def FiniteMoments : Prop :=
  (∀ t ∈ Icc (-1 : ℝ) 1, 0 < D₀ t ∧ D₀ t ≤ 1 ∧ |b.eval t| < 6) ∧
  m 4 < -1/10^4 ∧ (∀ n ∈ Icc 5 99, m n < 0) ∧
  ∀ i : Fin 5, let q := node (i.val+3)
    let a := (![5378,5535,5810,5748,5948] : Fin 5 → ℝ) i
    let s := (-1:ℝ)^i.val * ∑ n ∈ Finset.range 25, c n*m n*q^n
    a/10^14 ≤ s-12*q^25/(1-q) ∧ s+12*q^25/(1-q) ≤ (a+1)/10^14

/-- Infinite tail, fourth derivative and exterior intervals. -/
def Fourth : Prop :=
  (∀ n : ℕ, 100 ≤ n → m n ≤ 2*(9/10)^n +
    (20*β-1/20+(4/5)^(n+1)/4)/((n : ℝ)+1) ∧ m n < 0) ∧
  (∀ j ∈ Icc 3 7, 5/10^11 < (-1:ℝ)^(j-3)*F (node j)) ∧
  ∀ q ∈ Ioo (0 : ℝ) 1,
    HasSum (fun n => c n*m n*q^n) (F q) ∧
    AnalyticAt ℝ F q ∧ 9/10^5 < iteratedDeriv 4 F q ∧
    (q ≤ node 7 ∨ node 3 ≤ q → 5/10^11 < F q)

/-- No compactness assumption on the actual solution set at either pole. -/
def FullBranch : Prop :=
  ∀ σ ∈ signs, ∀ r ∈ realDomain examplePair, 0 < σ*r → let q := qOf r
    q ∈ Ioo (0 : ℝ) 1 ∧ initial σ q = r ∧
    Follows (fun t w => -2*σ*ε*Real.sqrt (q/M)*b.eval t*Real.sqrt (1-q*D₀ t+w))
      (-1) 1 0 (W r) ∧
    (∀ t ∈ Icc (-1 : ℝ) 1, |W r t| < 100*ε ∧ 0 < 1-q*D₀ t+W r t) ∧
    |J σ q-F q| ≤ 12*Real.sqrt (100*ε) ∧ 12*Real.sqrt (100*ε) < 1/10^11 ∧
    (r ∈ closed examplePair (-1) ↔ J σ q = 0)

def root (z : ℂ) : ℂ := z^(1/2 : ℂ)
def complexJ (w : ℝ → ℂ) (q : ℂ) : ℂ :=
  ∫ t in (-1 : ℝ)..1, ((b.eval t : ℝ) : ℂ) * root (1-q*D₀ t+w t)

/-- Holomorphic shots in q, real reconstruction and the Cauchy estimate. -/
def Interior : Prop :=
  ∀ σ ∈ signs, ∀ q ∈ Icc (node 7) (node 3), let r := initial σ q
    r ∈ realDomain examplePair ∧ qOf r = q ∧ 0 < σ*r ∧
    (∃ w : ℂ → ℝ → ℂ, let K := Metric.closedBall (q : ℂ) (1/50)
      AnalyticOnNhd ℂ (fun z => complexJ (w z) z) K ∧
      (∀ z ∈ K,
        Follows (fun t u => -2*(σ:ℂ)*ε*root (z/M)*b.eval t*root (1-z*D₀ t+u))
          (-1) 1 0 (w z) ∧
        (∀ t ∈ Icc (-1 : ℝ) 1, ‖w z t‖ < 100*ε ∧
          7/10 < (1-z*(D₀ t : ℂ)+w z t).re) ∧
        ‖complexJ (w z) z-complexJ 0 z‖ ≤ 1200*ε) ∧
      (∀ u : ℝ, (u : ℂ) ∈ K → complexJ (w u) u = (J σ u : ℂ))) ∧
    AnalyticAt ℝ (J σ) q ∧
    |iteratedDeriv 4 (J σ) q-iteratedDeriv 4 F q| ≤ 24*1200*ε*50^4 ∧
    (J σ q = 0 → analyticOrderAt (J σ) q = analyticOrderAt (D examplePair) r)

/-- One graph of each sign per stated reciprocal interval, and none unaccounted for. -/
def Count : Prop :=
  RationalCubics examplePair ∧ Realizes examplePair (-1) 4 4 ∧
  analyticOrderAt (displacement examplePair (-1)) (0 : ℝ) = 2 ∧
  ∀ σ ∈ signs, ∀ j : ℕ, 3 ≤ j → j ≤ 6 →
    ∃! r : ℝ, r ∈ closed examplePair (-1) ∧ 0 < σ*r ∧
      (j : ℝ) < |r⁻¹| ∧ |r⁻¹| < (j : ℝ)+1

end
end SmalePugh.Support.Supplement.Four
end

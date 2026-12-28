module

public import SmalePugh.Support.Wronskians
public import Mathlib.Data.Nat.Choose.Basic

/-!
# The large-argument Wronskian computation and analytic tails (Appendix C.1)

The closed propositions are obligations for the proof stage. No proof is imported for them.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace SmalePugh.Support.Cubic.Kernels
@[expose] public section

open Polynomial

def wedge (f g : Polynomial ℝ) : Polynomial ℝ :=
  f*g.derivative - f.derivative*g

def det2 (p : Polys) := wedge (p 0) (p 1)
def det3 (p : Polys) :=
  det2 p * (p 2).derivative.derivative +
  wedge (p 1) (p 2) * (p 0).derivative.derivative +
  wedge (p 2) (p 0) * (p 1).derivative.derivative

def term (f : Polynomial ℝ) (j : ℕ) : ℝ :=
  (Nat.choose (2*j) j : ℝ) / 4^j *
    ∫ t in (-1 : ℝ)..1, f.eval t * (1-W.eval t/8)^j

def truncation (f : Polynomial ℝ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range 702, C (term f j) * X^j

def series (i : Fin 3) (q : ℝ) : ℝ := ∑' j : ℕ, term (basis i) j * q^j
def argument (y : ℝ) := 8/(8+y^2)

def partialSeries (j : ℕ) : Polynomial ℝ :=
  let p := fun i => truncation (basis i)
  let f := if j = 2 then det2 p else det3 p
  ∑ i ∈ Finset.range 700, C (f.coeff i) * X^i

/-- Finite tests (C.1). The small positive leading term in the third
determinant comes only after the two exact zero coefficients. -/
def SeriesChecks : Prop :=
  let p := fun i => truncation (basis i)
  (∀ j : ℕ, j < 700 → (det2 p).coeff j < 0) ∧ (det2 p).coeff 0 < -1/4 ∧
  (det3 p).coeff 0 = 0 ∧ (det3 p).coeff 1 = 0 ∧
  (∀ j : ℕ, 2 ≤ j → j < 700 → 0 < (det3 p).coeff j) ∧
  1/20000 < (det3 p).coeff 2 ∧
  (8/9 : ℝ)*(704/703)^5 < 9/10 ∧
  10*6*12^3*703^5*(8/9 : ℝ)^698 < 1/10^16 ∧
  6*(8/9 : ℝ)^702 + 1/2^130 < 1/10^30

/-- Series convergence, determinant tails and the signed determinant Jacobian. -/
def SeriesTails : Prop :=
  (∀ t ∈ Icc (-1 : ℝ) 1, 0 ≤ W.eval t ∧ W.eval t ≤ 8) ∧
  (∀ i, AnalyticOnNhd ℝ (series i) (Ioo (-1) 1) ∧ ∀ j, |term (basis i) j| ≤ 12) ∧
  (∀ q ∈ Ioc (0 : ℝ) (8/9), ∀ j : ℕ, 2 ≤ j → ∀ hj : j ≤ 3,
    |wr series j q hj - (partialSeries j).eval q| < q^2/10^16) ∧
  ∀ K, Continues basis K → ∀ y ∈ Ici (1 : ℝ),
    (∀ i, K i y = series i (argument y) / Real.sqrt (8+y^2)) ∧
    ∀ j : ℕ, 2 ≤ j → ∀ hj : j ≤ 3, wr K j y hj =
      (Real.sqrt (8+y^2))⁻¹ ^ j * deriv argument y ^ (j*(j-1)/2) * wr series j (argument y) hj

def HighSigns : Prop :=
  (∀ q ∈ Ioc (0 : ℝ) (8/9), wr series 2 q < 0 ∧ 0 < wr series 3 q) ∧
  ∀ K, Continues basis K → Strict K (Ici 1)

end
end SmalePugh.Support.Cubic.Kernels
end

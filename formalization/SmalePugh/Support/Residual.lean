module

public import SmalePugh.Support.Series

/-!
# Regular differential system and the small-argument error bound (Appendix C.2)

The closed propositions are obligations for the proof stage. No proof is imported for them.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace SmalePugh.Support.Cubic.Kernels
@[expose] public section

open Polynomial

def monomials : Polys := fun i => X^i.val
def denom : Polynomial ℝ := 2*(1331*X^3+9608*X^2+17072*X+7168)

/-- Coefficients in v of D Pᵢ, bᵢ and Tᵢⱼ. -/
structure System where
  DP : Fin 3 → Fin 4 → Polynomial ℝ
  b : Polys
  T : Fin 3 → Polys

def cleared (A : System) (v : ℝ) (i : Fin 3) : Polynomial ℝ :=
  ∑ j : Fin 4, C ((A.DP i j).eval v)*X^j.val

def integralQuadratic (P : Polynomial ℝ) : Prop :=
  P.natDegree ≤ 2 ∧ ∀ i : ℕ, ∃ k : ℤ, P.coeff i = k

/-- Clear denominators in (C.3) before evaluating at any v. -/
def Exact (A : System) : Prop :=
  ∀ i, integralQuadratic (A.b i) ∧ (∀ j, integralQuadratic (A.T i j)) ∧
    (∀ j, integralQuadratic (A.DP i j)) ∧ ∀ v : ℝ, let P := cleared A v i
      let R := C v+W
      (A.b i).eval v = P.eval (-1)-P.eval 1 ∧
      C (2*denom.eval v)*X^i.val + P*W.derivative - 2*P.derivative*R =
        2*R*(∑ j : Fin 3, C ((A.T i j).eval v)*X^j.val)

def translated (A : System) (i j : Fin 3) : Polynomial ℝ :=
  (1-X)*(A.T i j).comp ((1-X)^2)

def residual (A : System) (p : Polys) (i : Fin 3) : Polynomial ℝ :=
  denom.comp ((1-X)^2)*(p i).derivative + (A.b i).comp ((1-X)^2) -
    ∑ j, translated A i j * p j

/-- At a half-grid tie use the larger numerator (different from Table 1). -/
def up (x : ℝ) : ℝ := (⌊x*2^130 + 1/2⌋ : ℤ) / (2:ℝ)^130

def oneNorm (p : Polynomial ℝ) : ℝ := ∑ j ∈ Finset.range (p.natDegree+1), |p.coeff j|

def margins (f : Polynomial ℝ) : Prop :=
  ∀ i : ℕ, i ≤ f.natDegree → 1/1000 < ∑ j ∈ Finset.range (i+1), f.coeff j

def convert (p : Polys) : Polys :=
  ![p 0, -2*p 1, C (4/11)*p 0-C (8/77)*p 1-C (12/11)*p 2]

/-- The expression subtracted from the current (j+1)-coefficient cancels it,
leaving the exact update computed from the previously rounded coefficients. -/
def Rounded (A : System) (p : Polys) : Prop :=
  ∀ i, (p i).natDegree ≤ 300 ∧ (p i).coeff 0 = up ((truncation (monomials i)).eval (8/9)/3) ∧
    ∀ j : ℕ, j < 300 → (p i).coeff (j+1) =
      up ((p i).coeff (j+1) - (residual A p i).coeff j / (denom.eval 1*((j:ℝ)+1)))

def Margins (A : System) (p : Polys) : Prop :=
  let v := convert p
  (∀ i, oneNorm (residual A p i) < 1/10^23 ∧
    oneNorm (residual A p i).derivative < 1/10^23 ∧ oneNorm (v i) < 10 ∧
    oneNorm (v i).derivative < 10 ∧ oneNorm (v i).derivative.derivative < 10) ∧
  margins (-det2 v) ∧ margins (det3 v)

def ResidualChecks : Prop :=
  ∃ A : System, Exact A ∧ ∃ p : Polys, Rounded A p ∧ Margins A p

/-- Regular system, including the parameter endpoint after analytic continuation. -/
def DifferentialSystem : Prop :=
  (∃ I, Continues monomials I) ∧
  ∀ A, Exact A → ∀ I, Continues monomials I →
    (Continues basis ![I 0, fun y => -2*I 1 y,
      fun y => 4*I 0 y/11-8*I 1 y/77-12*I 2 y/11]) ∧
    (∀ i, ∀ y ∈ Ici (0 : ℝ), denom.eval (y^2)*deriv (I i) y =
      (A.b i).eval (y^2)-y*∑ j, (A.T i j).eval (y^2)*I j y) ∧
    ∀ i, ∀ y ∈ Icc (0 : ℝ) 1,
      10^4 < denom.eval (y^2) ∧
      (∑ j, |y*(A.T i j).eval (y^2)|) ≤ 4*denom.eval (y^2) ∧
      |deriv (fun x => denom.eval (x^2)) y| +
        (∑ j, |deriv (fun x => x*(A.T i j).eval (x^2)) y|) ≤ 100*denom.eval (y^2)

/-- Gronwall and its two differentiated estimates. The s ↦ 1−s reversal
negates both determinants when passing back to y. -/
def AnalyticErrors : Prop :=
  ∀ A p I K, Exact A → Rounded A p → Margins A p →
    Continues monomials I → Continues basis K →
    (∀ i, let e := fun s => (p i).eval s - I i (1-s)
      |e 0| < 1/10^30 ∧ ∀ s ∈ Icc (0 : ℝ) 1, |e s| < 1/10^24 ∧
        |deriv e s| < 1/10^23 ∧ |iteratedDeriv 2 e s| < 1/10^20) ∧
    ∀ s ∈ Icc (0 : ℝ) 1,
      |(det2 (convert p)).eval s + wr K 2 (1-s)| < 1/10^12 ∧
      |(det3 (convert p)).eval s + wr K 3 (1-s)| < 1/10^12

def LowSigns : Prop := ∀ K, Continues basis K → Strict K (Icc 0 1)

end
end SmalePugh.Support.Cubic.Kernels
end

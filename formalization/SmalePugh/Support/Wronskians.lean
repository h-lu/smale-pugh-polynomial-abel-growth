module

public import SmalePugh.Support.Endpoint

/-!
# One-sided analytic extensions, Wronskians and the last critical value (§10.1)

The closed propositions are obligations for the proof stage. No proof is imported for them.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace SmalePugh.Support.Cubic.Kernels
@[expose] public section

open Polynomial

abbrev Triple := Fin 3 → ℝ → ℝ
abbrev Three := Fin 3 → ℝ
abbrev Polys := Fin 3 → Polynomial ℝ

def basis : Polys := ![1,U.derivative,L.derivative]
def numer (v : Three) : Polynomial ℝ := C (v 0) + C (v 1)*U.derivative + C (v 2)*L.derivative

/-- Raw improper integral for y ≥ 0. Values assigned at single time endpoints
do not affect integrals. Its even formula for y < 0 is never differentiated. -/
def raw (f : Polynomial ℝ) (y : ℝ) : ℝ :=
  ∫ t in (-1 : ℝ)..1, f.eval t / Real.sqrt (y^2+W.eval t)

def F (f : Polynomial ℝ) (y : ℝ) : ℝ :=
  ∫ t in (-1 : ℝ)..1, f.eval t * Real.sqrt (y^2+W.eval t)

def Continues (b : Polys) (K : Triple) : Prop :=
  ∀ i, AnalyticOnNhd ℝ (K i) (Ici 0) ∧ EqOn (K i) (raw (b i)) (Ici 0)

def H (K : Triple) (v : Three) (y : ℝ) : ℝ :=
  v 0*K 0 y + v 1*K 1 y + v 2*K 2 y

/-- Wronskian of the first j columns, taken in their displayed order. -/
def wr (K : Triple) (j : ℕ) (y : ℝ) (hj : j ≤ 3 := by omega) : ℝ :=
  (Matrix.of (fun a b : Fin j => iteratedDeriv a.val (K (Fin.castLE hj b)) y)).det

def Strict (K : Triple) (S : Set ℝ) : Prop :=
  ∀ y ∈ S, 0 < K 0 y ∧ 0 < wr K 2 y ∧ wr K 3 y < 0

/-- Lemma 10.1. Multiplicity at zero uses the analytic continuation from y > 0. -/
def Wronskians : Prop :=
  (∀ i : Fin 3, IntervalIntegrable (fun t => (basis i).eval t / Real.sqrt (W.eval t))
    MeasureTheory.volume (-1) 1) ∧
  (∃ K, Continues basis K) ∧
  ∀ K, Continues basis K → Strict K (Ici 0) ∧
    ∀ v : Three, v ≠ 0 → AnalyticOnNhd ℝ (H K v) (Ici 0) ∧ zeros (H K v) (Ici 0) ≤ 2

def Hprimitive (K : Triple) (v : Three) (y : ℝ) :=
  F (numer v) 0 + ∫ t in (0 : ℝ)..y, t*H K v t

/-- An ordered pair of zeros may represent a double zero, also at y = 0. -/
def TwoZeros (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  0 ≤ a ∧ a ≤ b ∧ f a = 0 ∧ f b = 0 ∧ (a = b → 2 ≤ analyticOrderAt f a)

def Curvature : Prop :=
  ∀ K, Continues basis K → let X := fun y => K 1 y / K 0 y
    let Z := fun y => K 2 y / K 0 y
    Tendsto X atTop (𝓝 0) ∧ Tendsto Z atTop (𝓝 0) ∧ ∀ y ∈ Ici (0 : ℝ),
      0 < deriv X y ∧ deriv X y = wr K 2 y / K 0 y ^ 2 ∧
      deriv (fun t => deriv Z t / deriv X t) y = K 0 y * wr K 3 y / wr K 2 y ^ 2 ∧
      deriv (fun t => deriv Z t / deriv X t) y < 0

/-- Lemma 10.2. The critical-point equation removes the automatic factor y. -/
def Critical : Prop :=
  ∀ K, Continues basis K → ∀ v : Three, v ≠ 0 →
    EqOn (Hprimitive K v) (F (numer v)) (Ici 0) ∧
    AnalyticOnNhd ℝ (Hprimitive K v) (Ici 0) ∧
    (∀ y ∈ Ici (0 : ℝ), HasDerivAt (Hprimitive K v) (y * H K v y) y) ∧
    (v 0 = 0 → zeros (H K v) (Ici 0) ≤ 1) ∧
    (0 < v 0 → ∀ a b : ℝ, TwoZeros (H K v) a b →
      0 < F (numer v) b ∧ v 0*F 1 b < F (numer v) b ∧
        ∀ y ∈ Ici b, v 1*K 1 y + v 2*K 2 y < 0)

end
end SmalePugh.Support.Cubic.Kernels
end

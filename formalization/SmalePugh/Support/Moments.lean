module

public import SmalePugh.Support.Core
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Rank, splitting and the signed Abel perturbation (§4.1–4.3)

The closed propositions are obligations for the proof stage. No proof is imported for them.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace SmalePugh.Support.Moments
@[expose] public section

open Polynomial

/-- Here q is (P,b), so A = P' and B = ε b. -/
def perturb (q : Pair) (ε : ℝ) : Pair := (q.1.derivative, C ε * q.2)
def ends (a : ℝ) (P : Polynomial ℝ) : Prop := P.eval a = 0 ∧ P.eval 1 = 0

def moment (a : ℝ) (q : Pair) (j : ℕ) : ℝ :=
  ∫ t in a..1, q.2.eval t * q.1.eval t ^ j

def radical (a : ℝ) (q : Pair) (u : ℝ) : ℝ :=
  ∫ t in a..1, q.2.eval t * Real.sqrt (1-2*u*q.1.eval t)

def allowed (a : ℝ) (q : Pair) (u : ℝ) : Prop :=
  ∀ t ∈ Icc a 1, 0 < 1-2*u*q.1.eval t

def simple (a : ℝ) (q : Pair) (u : ℝ) : Prop :=
  0 < u ∧ allowed a q u ∧ radical a q u = 0 ∧ deriv (radical a q) u ≠ 0

/-- The normalized z-displacement uses the true Abel endpoint with r = σ√u. -/
def divided (a : ℝ) (q : Pair) (σ : ℝ) (x : ℝ × ℝ) : ℝ :=
  let ε := x.1
  let u := x.2
  if ε = 0 then radical a q u
  else ((ret (perturb q ε) a (σ*Real.sqrt u))⁻¹ ^ 2 - u⁻¹) / (-2*σ*ε/Real.sqrt u)

def RadicalVariation : Prop :=
  ∀ (a : ℝ) (q : Pair), a < 1 → ends a q.1 →
    (∀ u, allowed a q u → AnalyticAt ℝ (radical a q) u) ∧
    (∀ j : ℕ, iteratedDeriv j (radical a q) 0 =
      (-2 : ℝ)^j * (∏ i ∈ Finset.range j, ((1/2 : ℝ)-i)) * moment a q j) ∧
    ∀ σ ∈ signs, ∀ u, 0 < u → allowed a q u →
      AnalyticAt ℝ (divided a q σ) (0,u) ∧
      (∀ᶠ x in 𝓝 ((0,u) : ℝ × ℝ), σ * Real.sqrt x.2 ∈ domain (perturb q x.1) a) ∧
      (simple a q u → ∀ V ∈ 𝓝 (σ * Real.sqrt u), ∀ᶠ ε in 𝓝[≠] (0 : ℝ),
        ∃ r ∈ V, 0 < σ*r ∧ Hyperbolic (perturb q ε) a r)

abbrev Vec (l : ℕ) := Fin l → ℝ

def Family {l : ℕ} (a : ℝ) (Q : Vec l → Pair) (x : Vec l) : Prop :=
  (∃ d : ℕ, ∀ᶠ y in 𝓝 x, DegreeLE (Q y) d ∧ ends a (Q y).1) ∧
    ∀ j : ℕ, AnalyticAt ℝ (fun y => (Q y).1.coeff j) x ∧
      AnalyticAt ℝ (fun y => (Q y).2.coeff j) x

def rows {l : ℕ} (a : ℝ) (Q : Vec l → Pair) (s : ℕ) (x : Vec l) : Vec s :=
  fun j => moment a (Q x) j

def Rank {l : ℕ} (a : ℝ) (Q : Vec l → Pair) (x : Vec l) (s : ℕ) : Prop :=
  DifferentiableAt ℝ (rows a Q s) x ∧ Function.Surjective (fderiv ℝ (rows a Q s) x)

def Regular {l : ℕ} (a : ℝ) (Q : Vec l → Pair) (x : Vec l) (s : ℕ) : Prop :=
  rows a Q s x = 0 ∧ Rank a Q x s ∧ moment a (Q x) s ≠ 0

def Near (p : Pair) (a σ r : ℝ) : Set ℝ :=
  {z | Hyperbolic p a z ∧ ∀ t ∈ Icc a 1, 0 < σ * path p a z t ∧ |path p a z t| < r}

/-- Lemma 4.1. Rank in the actual analytic parameters, with the identically
zero alternative interpreted on the germ. One perturbation works for both signs. -/
def Splitting : Prop :=
  ∀ (l s : ℕ) (a : ℝ) (Q : Vec l → Pair) (x : Vec l), 1 ≤ s → a < 1 → Family a Q x →
    (Regular a Q x s ∨ ((∀ᶠ u in 𝓝 (0 : ℝ), radical a (Q x) u = 0) ∧ Rank a Q x (s+1))) →
    ∀ V ∈ 𝓝 x, ∀ δ : ℝ, 0 < δ → ∃ y ∈ V, ends a (Q y).1 ∧
      (∃ τ : ℝ, 0 < τ ∧ s*τ < δ ∧ ∀ j : ℕ, 1 ≤ j → j ≤ s → simple a (Q y) (j*τ)) ∧
      ∀ᶠ ε in 𝓝[≠] (0 : ℝ), let p := perturb (Q y) ε
        0 ∈ isolated p a ∧ ↑(2*s+1) ≤ count p a ∧ ∀ σ ∈ signs, ↑s ≤ (Near p a σ δ).encard

def W (m : ℕ) : Polynomial ℝ := X^(m-1) * (1-X)
def V (n : ℕ) (P : Polynomial ℝ) : Prop := P.natDegree ≤ n ∧ ends 0 P

def beta (m j : ℕ) (f : Polynomial ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, f.eval t * (W m).eval t ^ j

/-- The rank calculation works for *any* distinct nonnegative exponents. -/
def BetaRank : Prop :=
  ∀ m : ℕ, 2 ≤ m →
    (∀ a j : ℕ, beta m j (X^a) / beta m j 1 =
      ∏ i ∈ Finset.range a, (((m : ℝ)-1)*j + i + 1) / (m*(j : ℝ) + i + 2)) ∧
    ∀ N : ℕ, 1 ≤ N → ∀ e : Fin (N-N/m) → ℕ, Function.Injective e →
      ∀ v : Vec (N-N/m), ∃ f : Polynomial ℝ, f.natDegree ≤ N-1 ∧
        ∀ i, beta m (e i) f = v i

/-- Full image of the variation U, including the endpoint constraints. -/
def VariationRange : Prop :=
  ∀ m n : ℕ, 2 ≤ m → m ≤ n → let k := n/m
    ∀ U, V (n+(k-1)*m) U ↔ ∃ P L, V n P ∧ V n L ∧ U = C (k : ℝ)*W m^(k-1)*P-L

def linearFamily (m n : ℕ) (x : Vec (2*(n-1)+1)) : Pair :=
  let P := X*(1-X)*poly (fun i : Fin (n-1) => x ⟨i.val, by omega⟩)
  let L := X*(1-X)*poly (fun i : Fin (n-1) => x ⟨n-1+i.val, by omega⟩)
  (W m + P, (W m^(n/m)+L).derivative + C (x (Fin.last _)))

/-- Proposition 4.2 and the rank at the reference center. -/
def LinearBound : Prop :=
  ∀ d m : ℕ, let n := d+1
    2 ≤ m → m ≤ n → let k := n/m
      let s := n+(k-1)*m-2*k
      (∀ᶠ u in 𝓝 (0 : ℝ), radical 0 (linearFamily m n 0) u = 0) ∧
      Rank 0 (linearFamily m n) 0 (s+1) ∧ ↑(2*s+1) ≤ HP d

/-- Take m of order √(d+1) in Proposition 4.2. -/
def AsymptoticBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop,
    (⌈4*(d : ℝ) - C * Real.sqrt d⌉₊ : ℕ∞) ≤ HP d

/-- The cubic chart, in order β,k,R,p. -/
def cubicChart (z : Vec 4) : Pair :=
  ((1-X^2)*(X+C (z 3)+C (z 2)*(X^2-C (z 1))), C (2*(1+z 1))*X-4*X^3+C (z 0))

def cubicPoint : Vec 4 := ![0,-1/7,-11/4,1/7]

def jacobian {l : ℕ} (F : Vec l → Vec l) (x : Vec l) : Matrix (Fin l) (Fin l) ℝ :=
  Matrix.of (fun i j => fderiv ℝ F x (Pi.single j 1) i)

def CubicRank : Prop :=
  Regular (-1) cubicChart cubicPoint 4 ∧
  moment (-1) (cubicChart cubicPoint) 4 = -131072/101846745 ∧
  (jacobian (rows (-1) cubicChart 4) cubicPoint).det = -16777216/38239826625 ∧
  ∀ δ : ℝ, 0 < δ → ∃ p : Pair, NormalizedNoncenter p ∧
    ∀ σ ∈ signs, 4 ≤ (Near p (-1) σ δ).encard

end
end SmalePugh.Support.Moments
end

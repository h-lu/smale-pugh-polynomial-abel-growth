module

public import SmalePugh.Support.Lens
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Two opposite return legs and compressed planar degree (Appendix A)

The closed propositions are obligations for the proof stage. No proof is imported for them.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace SmalePugh.Support.Compression
@[expose] public section

open Planar Lens

/-- The centered primitive q and its endpoint-preserving height equation. -/
def q (p : Pair) (t : ℝ) : ℝ := ∫ u in (0 : ℝ)..t, p.2.eval u - meanB p
def active (p : Pair) (t h : ℝ) : ℝ := -meanB p - p.1.eval t / (h - q p t)
def factor (σ τ : ℝ) : ℝ := Real.exp (-σ*τ/2)

/-- The sign constraint on the active leg concerns h − q, even if h itself crosses zero. -/
def Factored (p : Pair) (τ σ : ℝ) (I : ℝ × ℝ) (T : ℝ → ℝ) : Prop :=
  σ ∈ signs ∧ Bracket (fun r => factor σ τ * T r - r) I ∧
    ∃ m : ℝ, 0 < m ∧ ∀ r ∈ Icc I.1 I.2, ∃ x,
      Follows (active p) 0 1 r x ∧ x 1 = T r ∧
        ∀ t ∈ Icc (0 : ℝ) 1, m ≤ σ * (x t - q p t)

/-- First shift the scalar equation and then choose a small multiplier. Two further
brackets go to opposite infinities. All N+2 use a common parameter τ. -/
def FactorBrackets : Prop :=
  ∀ (p : Pair) (N : ℕ) (s : Fin N → ℝ), Selection p false s →
    ∀ ε : ℝ, 0 < ε → ∃ h : ℝ, 0 < |h| ∧ |h| < ε ∧
      let b : Pair := (p.1, p.2 + Polynomial.C h)
      meanB b ≠ 0 ∧ q b 0 = 0 ∧ q b 1 = 0 ∧
      ∀ L : ℝ, ∃ τ : ℝ, τ * meanB b < 0 ∧ |τ| < ε ∧
        ∃ I : Fin (N+2) → ℝ × ℝ, Separated I ∧
          (∀ i, ∃ σ T, Factored b τ σ (I i) T) ∧
          (∃ i, L < (I i).1) ∧ ∃ j, (I j).2 < -L

/-- Number of independent powers on the approximating graph. -/
def capacity (n m : ℕ) : ℕ := Nat.choose (n+2) 2 - Nat.choose (n-m+2) 2

def graph (m : ℕ) (η t : ℝ) : ℝ := (1 + η*t) ^ m
def chord (m : ℕ) (η t : ℝ) : ℝ := 1 + (graph m η 1 - 1) * t

def Fits (m n : ℕ) (η : ℝ) (Q A : BiPoly) : Prop :=
  DegreeField Q A n ∧ val Q 0 (graph m η 0) = 0 ∧ val Q 1 (graph m η 1) = 0

def Approximates (p : Pair) (m : ℕ) (η ε : ℝ) (Q A : BiPoly) : Prop :=
  CloseC1 (Icc 0 1) ε (fun t => val Q t (graph m η t)) (q p) ∧
  CloseC1 (Icc 0 1) ε (fun t => val A t (graph m η t))
    (fun t => p.1.eval t - meanB p * q p t)

/-- C¹ interpolation on the graph only. There is no bound on off-graph coefficients. -/
def GraphApproximation : Prop :=
  ∀ (m n d : ℕ) (p : Pair), 1 ≤ m → m ≤ n → d + 2 ≤ capacity n m → DegreeLE p d →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ η in 𝓝[>] (0 : ℝ),
      ∃ Q A, Fits m n η Q A ∧ Approximates p m η ε Q A

def F (u : ℝ) : ℝ := (u-1)*u*(2-u)
def H (m : ℕ) (η e : ℝ) (x : ℝ × ℝ) : ℝ := F (x.2 / graph m η x.1) / e

/-- Unscaled field on the open strip, including points with V = 0. -/
def slow (μ τ : ℝ) (m : ℕ) (η e δ : ℝ) (Q A : BiPoly) (x : ℝ × ℝ) : ℝ × ℝ :=
  let t := x.1
  let z := x.2
  let L := chord m η t
  let s := z / L
  let V := (z - graph m η t) / e
  let θ := τ * chord m η 1 / Real.log (1/e)
  let G := deriv F s + θ * t * (z-L) / L^2
  let W := -μ * s * (2-s) * V - val A t z / L^2
  let dt := L^2 * G * V - val Q t z
  (dt, (m : ℝ)*η/(1+η*t)*z*dt - δ*dk t/k t * L^3*F s*V + e*L^2*W)

/-- Multiplication by the positive polynomial k T₀ takes place before extending to the plane. -/
def Cleared (f g : BiPoly) (μ τ : ℝ) (m : ℕ) (η e δ : ℝ) (Q A : BiPoly) : Prop :=
  ∀ t ∈ Ioo (0 : ℝ) 1, ∀ z, field f g (t,z) =
    (k t * (1+η*t)) • slow μ τ m η e δ Q A (t,z)

def ClearingDegree : Prop :=
  ∀ (n m : ℕ) (μ τ η e δ : ℝ) (Q A : BiPoly),
    1 ≤ m → m ≤ n → 0 < η → 0 < e → 0 < δ → Fits m n η Q A →
    ∃ f g, DegreeField f g (max (m+5) (n+3)) ∧ Cleared f g μ τ m η e δ Q A

/-- Right turn goes from u near one to u near 1+σ. Left turn reverses those roles.
The sign of V is fixed here. The entire flight stays strictly in the open strip. -/
def Connection (f g : BiPoly) (m : ℕ) (η e δ σ : ℝ) (right : Bool) (a b : ℝ) : Prop :=
  let cut := if right then 1 - δ^2 else δ^2
  let input := if right then 1 else 1+σ
  let output := if right then 1+σ else 1
  ∃ T : ℝ, 0 < T ∧ ∃ z : ℝ → ℝ × ℝ,
    Follows (fun _ x => σ • field f g x) 0 T (z 0) z ∧
    (z 0).1 = cut ∧ (z T).1 = cut ∧ H m η e (z 0) = a ∧ H m η e (z T) = b ∧
    |(z 0).2 / graph m η cut - input| < 1/4 ∧
    |(z T).2 / graph m η cut - output| < 1/4 ∧
    (∀ s ∈ Icc (0 : ℝ) T, let x := z s
      x.1 ∈ Ioo 0 1 ∧ 0 < σ * (x.2 - graph m η x.1)) ∧
    (∀ s ∈ Ioo (0 : ℝ) T, if right then cut < (z s).1 else (z s).1 < cut) ∧
    (field f g (z 0)).1 ≠ 0 ∧ (field f g (z T)).1 ≠ 0

/-- Uniform cut transitions with the order of parameters of Appendix A.4. -/
def TurnLimits : Prop :=
  ∀ (n m : ℕ) (μ τ η : ℝ) (Q A : BiPoly), 1 ≤ m → m ≤ n → 0 < η →
    Fits m n η Q A → ∀ σ ∈ signs, ∀ K : Set ℝ, IsCompact K → (∀ h ∈ K, 0 < σ*h) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ᶠ δ in 𝓝[>] (0 : ℝ),
    ∀ f g, Cleared f g μ τ m η e δ Q A → ∀ a ∈ K, ∀ right : Bool, ∃ b,
      Connection f g m η e δ σ right a b ∧
      |b - (if right then factor σ τ * a else a)| < ε

def sectionSet (m : ℕ) (η δ : ℝ) : Set (ℝ × ℝ) :=
  {x | x.1 = δ^2 ∧ |x.2 / graph m η x.1 - 1| < 1/4}

/-- One leg between the cuts. The sign restriction on H is imposed only on the
outer branch. Elapsed flow time s is separate from the coordinate t. -/
def Leg (f g : BiPoly) (m : ℕ) (η e δ σ a ε : ℝ) (outer : Bool) (h : ℝ → ℝ) : Prop :=
  let left := δ^2
  let right := 1-δ^2
  ∃ T : ℝ, 0 < T ∧ ∃ z : ℝ → ℝ × ℝ,
    Follows (fun _ x => σ • field f g x) 0 T (z 0) z ∧
    (z 0).1 = (if outer then right else left) ∧ H m η e (z 0) = a ∧
    (z T).1 = (if outer then left else right) ∧
    ∀ s ∈ Icc (0 : ℝ) T, let x := z s
      x.1 ∈ Icc left right ∧ |H m η e x-h x.1| < ε ∧
      |x.2 / graph m η x.1 - (if outer then 1+σ else 1)| < 1/4 ∧
      (if outer then 0 < σ * H m η e x ∧ σ * (field f g x).1 < 0
       else 0 < σ * (field f g x).1)

/-- Active tracking and outer near-identity on actual compact tubes for the
same field. The active coordinate may pass through zero. -/
def BothLegs : Prop :=
  ∀ (p : Pair) (τ : ℝ) (d n m : ℕ), DegreeLE p d → 1 ≤ m → m ≤ n →
    d+2 ≤ capacity n m → ∀ (K : Set ℝ) (b L ε : ℝ),
    IsCompact K → 0 < b → 0 < L → 0 < ε →
    ∀ᶠ η in 𝓝[>] (0 : ℝ),
    ∃ Q A, Fits m n η Q A ∧ Approximates p m η ε Q A ∧
    ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ᶠ δ in 𝓝[>] (0 : ℝ),
    ∀ f g, Cleared f g (meanB p) τ m η e δ Q A → ∀ σ ∈ signs, ∀ a ∈ K,
      (b ≤ σ*a → Leg f g m η e δ σ a ε true (fun _ => a)) ∧
      ∀ h, Follows (active p) 0 1 a h →
        (∀ t ∈ Icc (0 : ℝ) 1, |h t| ≤ L ∧ b ≤ σ * (h t-q p t)) →
        Leg f g m η e δ σ a ε false h

/-- First η, then e, finally δ. All compact brackets of both signs use the same field.
On the active leg the estimate uses h−q. No division by V there is assumed. -/
def CompressedCircuit : Prop :=
  ∀ (p : Pair) (τ : ℝ) (d n m N : ℕ) (I : Fin N → ℝ × ℝ)
    (σ : Fin N → ℝ) (T : Fin N → ℝ → ℝ), DegreeLE p d → 1 ≤ m → m ≤ n →
    d+2 ≤ capacity n m → Separated I → (∀ i, Factored p τ (σ i) (I i) (T i)) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ η in 𝓝[>] (0 : ℝ),
    ∃ Q A, Fits m n η Q A ∧ Approximates p m η ε Q A ∧
    ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ᶠ δ in 𝓝[>] (0 : ℝ),
    ∃ f g, DegreeField f g (max (m+5) (n+3)) ∧ Cleared f g (meanB p) τ m η e δ Q A ∧
      Crossings f g (sectionSet m η δ) (H m η e) I ∧
      ∀ i, ∃ R, SectionMap f g (sectionSet m η δ) (H m η e) (σ i) (Icc (I i).1 (I i).2) R ∧
        ∀ h ∈ Icc (I i).1 (I i).2, |R h - factor (σ i) τ * T i h| < ε

/-- With m = n−2, the interpolation loss is exactly six. -/
def Threshold : Prop :=
  ∀ d : ℕ, 1 ≤ d → let n := compressionDegree d
    3 ≤ n ∧ d+8 ≤ Nat.choose (n+2) 2 ∧ d+2 ≤ capacity n (n-2) ∧
      max ((n-2)+5) (n+3) = n+3

end
end SmalePugh.Support.Compression
end

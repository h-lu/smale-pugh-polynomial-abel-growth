module

public import SmalePugh.Support.Passages
public import SmalePugh.Support.Moments

/-!
# Simultaneous moments and offsets, first variations (§6.1)

The closed propositions are obligations for the proof stage. No proof is imported for them.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace SmalePugh.Support.Scales
@[expose] public section

open Polynomial Saddles

/-- These indices depend on d,m, independently of the input length n_* in §5. -/
def n (d m : ℕ) := d+1-2*m
def k (d m : ℕ) := (n d m-1)/m
def J (d m : ℕ) := n d m + k d m * m
def s (d m : ℕ) := J d m - m - (J d m - m)/m - 2
def Budget (d m : ℕ) : Prop := 2 ≤ m ∧ Even m ∧ 4*m ≤ d

/-- Coordinates for T,S in Vₙ, for a in H·ℝ[t] of degree ≤ 2m, and for c. -/
abbrev Parameters (d m : ℕ) :=
  Vector (n d m-1) × Vector (n d m-1) × Vector (m+1) × ℝ

variable {m : ℕ}
def vanishing {l : ℕ} (x : Vector l) : Polynomial ℝ := X*(1-X)*poly x
def T (d : ℕ) (x : Parameters d m) := vanishing x.1
def S (d : ℕ) (x : Parameters d m) := vanishing x.2.1
def a (d : ℕ) (h : Pattern m) (x : Parameters d m) := h.H*poly x.2.2.1
def g (d : ℕ) (h : Pattern m) := h.H.derivative*h.H^(k d m+1)

/-- ε = θ², η = θ³. A itself is independent of b₀. -/
def A (d : ℕ) (h : Pattern m) (x : Parameters d m) (θ : ℝ) :=
  C (-1/2) * (h.H^2*(1+C (2*θ)*T d x)).derivative + C (θ^3)*a d h x

def Nodal (d : ℕ) (h : Pattern m) (x : Parameters d m) (w : Speeds m) (θ : ℝ)
    (f : Polynomial ℝ) : Prop :=
  f.natDegree ≤ m-1 ∧ ∀ i, f.eval (h.t i) =
    if θ = 0 then |h.H.derivative.eval (h.t i)| * w i 0
    else 2 * Real.sqrt (-(A d h x θ).derivative.eval (h.t i)) *
      Real.sinh (θ^3 * w i (θ^3) / 2) / θ^3

def b₀ (d : ℕ) (h : Pattern m) (x : Parameters d m) (w : Speeds m) (θ : ℝ) :=
  open Classical in if u : ∃ f, Nodal d h x w θ f then u.choose else (0 : Polynomial ℝ)

def b (d : ℕ) (h : Pattern m) (x : Parameters d m) (w : Speeds m) (θ : ℝ) :=
  b₀ d h x w θ + C x.2.2.2 * h.H^2 + (h.H^2 * S d x).derivative

def family (d : ℕ) (h : Pattern m) (w : Speeds m) (θ : ℝ) (x : Parameters d m) : Pair :=
  (A d h x θ, C (θ^2)*g d h + C (θ^3)*b d h x w θ)

def Good (h : Pattern m) : Prop := Proper h ∧ h.H.eval 0 = h.H.eval 1 ∧ 0 < h.H.eval 0

/-- Nodal interpolation is analytic through θ = 0 and imposes the exact ratios. -/
def Interpolation : Prop :=
  ∀ (d m : ℕ) (h : Pattern m) (w : Speeds m), Budget d m → Good h → Balanced w →
    ∀ x : Parameters d m,
      AnalyticAt ℝ (fun y : ℝ × Parameters d m => coords d (family d h w y.1 y.2)) (0,x) ∧
      ∀ᶠ y in 𝓝 ((0,x) : ℝ × Parameters d m),
        let p := family d h w y.1 y.2
        (∃! f, Nodal d h y.2 w y.1 f) ∧ DegreeLE p d ∧ Anchored h p ∧
        ∀ σ ∈ signs, ∀ i, ratio p σ (h.t i) = powers w (y.1^3) σ i

def gapRow (d : ℕ) (h : Pattern m) (w : Speeds m) (x : Parameters d m)
    (σ : ℝ) (i : Fin m) : ℝ :=
  gap h i (fun t => (a d h x).eval t) + σ * gap h i (fun t => |h.H.eval t| *
    ((b d h x w 0).eval t + (g d h).eval t * (T d x).eval t))

def functional (d : ℕ) (h : Pattern m) (w : Speeds m) (x : Parameters d m) (F : ℝ → ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..1, (b d h x w 0).eval t * F (h.H.eval t ^ 2)) +
    2 * ∫ t in (0 : ℝ)..1, (g d h).eval t * h.H.eval t ^ 2 *
      (T d x).eval t * deriv F (h.H.eval t ^ 2)

def momentRows (d : ℕ) (h : Pattern m) (w : Speeds m) (x : Parameters d m) :
    Vector (s d m+1) := fun i => functional d h w x (fun t => t ^ i.val)

/-- At θ = 0 this row is (6.3). Its actual value is dᵢ^σ/(−2θ³) elsewhere. -/
def gapHat (d : ℕ) (h : Pattern m) (w : Speeds m) (D : Transit m) (θ : ℝ)
    (x : Parameters d m) (σ : ℝ) (i : Fin m) : ℝ :=
  if θ = 0 then gapRow d h w x σ i
  else offset D (family d h w θ x) σ i / (-2*θ^3)

def joint (d : ℕ) (h : Pattern m) (w : Speeds m) (D : Transit m) (θ : ℝ)
    (x : Parameters d m) : Both m × Vector (s d m+1) :=
  ((gapHat d h w D θ x 1,gapHat d h w D θ x (-1)),momentRows d h w x)

def limiting (d : ℕ) (h : Pattern m) (w : Speeds m) (x : Parameters d m) (σ z : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..1, (a d h x).eval t) + σ*functional d h w x (fun X => Real.sqrt (z+X))

def start (h : Pattern m) (σ z : ℝ) : ℝ := σ / Real.sqrt (z + h.H.eval 0 ^ 2)

/-- The two endpoint values of the correction H²(1+2θT) agree. -/
def zHat (d : ℕ) (h : Pattern m) (w : Speeds m) (σ θ : ℝ) (x : Parameters d m) (z : ℝ) : ℝ :=
  if θ = 0 then limiting d h w x σ z
  else ((ret (family d h w θ x) 0 (start h σ z))⁻¹ ^ 2 - h.H.eval 0 ^ 2 - z) / (-2*θ^3)

def FirstVariations : Prop :=
  ∀ (d m : ℕ) (h : Pattern m) (w : Speeds m) sec D r,
    Budget d m → Good h → Balanced w → Law h sec D d r → ∀ x : Parameters d m,
      AnalyticAt ℝ (fun y : ℝ × Parameters d m => joint d h w D y.1 y.2) (0,x) ∧
      ∀ σ ∈ signs, ∀ z : ℝ, 0 < z →
        AnalyticAt ℝ (fun y : ℝ × Parameters d m × ℝ =>
          zHat d h w σ y.1 y.2.1 y.2.2) (0,x,z) ∧
        ∀ᶠ y in 𝓝 ((0,x,z) : ℝ × Parameters d m × ℝ),
          start h σ y.2.2 ∈ domain (family d h w y.1 y.2.1) 0

end
end SmalePugh.Support.Scales
end

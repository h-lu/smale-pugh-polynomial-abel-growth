module

public import SmalePugh.Support.Transit

/-!
# Offset scaling, gluing and passage at both endpoints (§5.3–5.4)

The closed propositions are obligations for the proof stage. No proof is imported for them.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace SmalePugh.Support.Saddles
@[expose] public section

open Polynomial Growth
variable {m : ℕ}

abbrev Both (l : ℕ) := Vector l × Vector l

def side (b : Both m) (σ : ℝ) : Vector m :=
  if σ = 1 then b.1 else b.2

/-- The last gap is the union of the two exterior time intervals. -/
def gap (h : Pattern m) (i : Fin m) (f : ℝ → ℝ) : ℝ :=
  if last i then (∫ t in h.t i..1, f t) + (∫ t in (0 : ℝ)..h.t (next i), f t)
  else ∫ t in h.t i..h.t (next i), f t

def deform (h : Pattern m) (a b b₀ : Polynomial ℝ) (e : ℝ) : Pair :=
  (-h.H*h.H.derivative + C e*h.H*a, C e*(b₀ + h.H*b))

/-- Linear variations in a,b with b₀ held at zero. A separate b₀ changes the ratios. -/
def OffsetDifferential : Prop :=
  ∀ (m d : ℕ) (h : Pattern m) s D r, Proper h → 2*m ≤ d → Law h s D d r →
    (∀ a b : Polynomial ℝ, a.natDegree ≤ m → b.natDegree ≤ m →
      ∀ σ ∈ signs, ∀ i,
      HasDerivAt (fun e => offset D (deform h a b 0 e) σ i)
        (-2 * gap h i (fun t => h.H.eval t*(a.eval t+σ * |h.H.eval t| * b.eval t))) 0 ∧
      HasDerivAt (fun e => Real.log (ratio (deform h a b 0 e) σ (h.t i))) 0 0) ∧
    ∀ b₀ : Polynomial ℝ, b₀.natDegree ≤ m-1 → ∀ i,
      HasDerivAt (fun e => Real.log (ratio (deform h 0 0 b₀ e) 1 (h.t i)))
        (b₀.eval (h.t i)/|h.H.derivative.eval (h.t i)|) 0

/-- Two independent m-row blocks, and the independent nodal interpolation. -/
def GapRank : Prop :=
  ∀ (m : ℕ) (h : Pattern m), Proper h → ∀ v : Vector m,
    (∃ b₀ : Polynomial ℝ, b₀.natDegree ≤ m-1 ∧
      ∀ i, b₀.eval (h.t i)/|h.H.derivative.eval (h.t i)| = v i) ∧
    ∀ weighted : Bool, ∃ f : Polynomial ℝ, f.natDegree ≤ m ∧
      ∀ i, gap h i (fun t => h.H.eval t * (if weighted then |h.H.eval t| else 1) *
        f.eval t) = v i

/-- All 2m actual offsets have a continuous local section at zero, at the
prescribed fixed exponents. No return-map existence is assumed in this condition. -/
def Vary (h : Pattern m) (D : Transit m) (d : ℕ) (r : ℝ)
    (w : Speeds m) (η : ℝ) (P : Both m → Pair) : Prop :=
  ContinuousAt (fun z => coords d (P z)) 0 ∧
  ∀ᶠ z in 𝓝 (0 : Both m), nearby h d r (P z) ∧
    ∀ σ ∈ signs, ∀ i, ratio (P z) σ (h.t i) = powers w η σ i ∧
      offset D (P z) σ i = side z σ i

def Prescribe : Prop :=
  ∀ (m : ℕ) (h : Pattern m) s D r, Proper h → Law h s D (2*m) r →
    ∀ w : Speeds m, Balanced w → ∀ δ : ℝ, 0 < δ → ∀ᶠ η in 𝓝[>] (0 : ℝ),
      ∃ P, Vary h D (2*m) r w η P ∧ close (P 0) (starPair h) δ ∧
        ∀ᶠ z in 𝓝 (0 : Both m), ∃ a b b₀ : Polynomial ℝ,
          a.natDegree ≤ m ∧ b.natDegree ≤ m ∧ b₀.natDegree ≤ m-1 ∧ P z = deform h a b b₀ 1

def Scales (p K : Vector m) (l : ℝ) (L : Vector (m+1)) : Prop :=
  L 0 = l ∧ (∀ j, 0 < L j) ∧ ∀ i, L i.succ = K i * (L i.castSucc) ^ p i

/-- Product one leaves a nontrivial positive factor in general. -/
def LapFactor : Prop :=
  ∀ (m : ℕ) (p K : Vector m), (∀ i, 0 < p i ∧ 0 < K i) → (∏ i, p i) = 1 →
    ∃ c : ℝ, 0 < c ∧ ∃ L : ℝ → Vector (m+1),
      (∀ l : ℝ, 0 < l → Scales p K l (L l) ∧ L l (Fin.last m) = c*l) ∧
      Tendsto L (𝓝[>] (0 : ℝ)) (𝓝 0)

/-- With b fixed choose offsets Lᵢ₊₁ bᵢ on each sign. -/
def Rescaled : Prop :=
  ∀ (m d : ℕ) (h : Pattern m) s D r w η P, Proper h → Law h s D d r →
    Vary h D d r w η P → ∀ (b : Both m) (L : ℝ → ℝ → Vector (m+1)),
    (∀ σ ∈ signs, Tendsto (L σ) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      ∀ l : ℝ, 0 < l → Scales (powers w η σ) (D.factor (P 0) σ) l (L σ l)) →
    ∀ I, PositiveInterval I → ∀ ε : ℝ, 0 < ε → ∀ᶠ l in 𝓝[>] (0 : ℝ),
      let z : Both m := (fun i => L 1 l i.succ * b.1 i, fun i => L (-1) l i.succ * b.2 i)
      ∀ σ ∈ signs, ∀ i : Fin m,
        (∀ x ∈ I, L σ l i.castSucc*x ∈ Ioo 0 r) ∧
        CloseC1 I ε (fun x => output h D (P z) σ i (L σ l i.castSucc*x) / L σ l i.succ)
          (fun x => x ^ powers w η σ i + side b σ i)

/-- All cyclic incoming distances are from a genuine full-time graph. -/
def smallIncoming (s : Vector m) (D : Transit m) (p : Pair) (σ δ : ℝ) : Set ℝ :=
  {x ∈ branch p σ | ∀ i, (path p 0 x (s i))⁻¹ ^ 2 - D.incoming p σ i ^ 2 ∈ Ioo 0 δ}

/-- Cyclic gluing and the section-to-interval multiplier. -/
def Glue : Prop :=
  ∀ (m d : ℕ) (h : Pattern m) s D r p, Proper h → Law h s D d r → nearby h d r p →
    ∀ σ ∈ signs, ∀ y : Vector m, (∀ i, y i ∈ Ioo 0 r ∧ output h D p σ i (y i) = y (next i)) →
      ∃! x : ℝ, x ∈ closed p 0 ∧ 0 < σ*x ∧
        (∀ i, (path p 0 x (s i))⁻¹ ^ 2 - D.incoming p σ i ^ 2 = y i) ∧
        HasDerivAt (ret p 0) (∏ i, deriv (output h D p σ i) (y i)) x

/-- Lemma 5.4. Fix η first, then use arbitrarily small actual offsets. -/
def Factors : Prop :=
  ∀ (m d n : ℕ) (h : Pattern m) s D r w η P, Proper h → Law h s D d r →
    0 < η → Compensated n w η → Vary h D d r w η P →
    ∀ V ∈ 𝓝 (0 : Both m), ∀ δ : ℝ, 0 < δ → ∃ z ∈ V, nearby h d r (P z) ∧
      ∀ σ ∈ signs, ↑(2^n - 1 : ℕ) ≤ (smallIncoming s D (P z) σ δ).encard

def nearGraph (h : Pattern m) (p : Pair) (σ ζ : ℝ) : Set ℝ :=
  {x ∈ branch p σ | ∀ t ∈ Icc (0 : ℝ) 1, |(path p 0 x t)⁻¹ - σ * (|h.H.eval t|)| < ζ}

/-- Theorem 5.1. m precedes the polynomial, whose norm is arbitrary. -/
def BothEnds : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in atTop, ∀ h : Pattern m, Proper h →
    ∀ ζ : ℝ, 0 < ζ → ∃ p : Pair, DegreeLE p (2*m) ∧ close p (starPair h) ζ ∧
      (∀ i, p.1.eval (h.t i) = 0) ∧
      ∀ σ ∈ signs, growth c m < (nearGraph h p σ ζ).encard

end
end SmalePugh.Support.Saddles
end

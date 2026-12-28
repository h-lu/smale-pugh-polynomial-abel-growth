module

public import SmalePugh.Support.Instructions
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.SpecialFunctions.Arsinh

/-!
# The saddle passage on the real reciprocal graphs (§5.1–5.2)

The closed propositions are obligations for the proof stage. No proof is imported for them.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace SmalePugh.Support.Saddles
@[expose] public section

open Polynomial

/-- Roots of H in time order. -/
structure Pattern (m : ℕ) where
  H : Polynomial ℝ
  t : Vector m

variable {m : ℕ}

def Proper (h : Pattern m) : Prop :=
  0 < m ∧ h.H.natDegree = m ∧ StrictMono h.t ∧ 0 < |h.H.eval 0| ∧
  |h.H.eval 0| = |h.H.eval 1| ∧
  ∀ i, h.t i ∈ Ioo (0 : ℝ) 1 ∧ h.H.eval (h.t i) = 0 ∧ h.H.derivative.eval (h.t i) ≠ 0

def starPair (h : Pattern m) : Pair := (-h.H*h.H.derivative,0)
def close (p q : Pair) (r : ℝ) : Prop := coeffNorm (p.1-q.1) < r ∧ coeffNorm (p.2-q.2) < r

def Anchored (h : Pattern m) (p : Pair) : Prop :=
  ∀ i, p.1.eval (h.t i) = 0 ∧ p.1.derivative.eval (h.t i) < 0

/-- The limiting reciprocal graphs themselves do not belong to the domain. -/
def FirstIntegral : Prop :=
  ∀ (m : ℕ) (h : Pattern m), Proper h →
    let p := starPair h
    let a := |h.H.eval 0|⁻¹
    Center p 0 ∧ (domain p 0 : Set ℝ) = Ioo (-a) a ∧
    ∀ r ∈ Ioo (-a) a, r ≠ 0 → ∀ t ∈ Icc (0 : ℝ) 1,
      (path p 0 r t)⁻¹ ^ 2 - h.H.eval t ^ 2 = r⁻¹ ^ 2 - h.H.eval 0 ^ 2

def next (i : Fin m) : Fin m := ⟨(i.val+1)%m, Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩
def last (i : Fin m) : Bool := decide (i.val+1 = m)

def Sections (h : Pattern m) (s : Vector m) : Prop :=
  ∀ i, s i ∈ Ioo 0 (h.t i) ∧ (last i = false → h.t i < s (next i))

def sector (p : Pair) (σ : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.2, -p.1.eval z.1 - σ*p.2.eval z.1*z.2)

def ratio (p : Pair) (σ t : ℝ) : ℝ :=
  Real.exp (2*σ * Real.arsinh (p.2.eval t / (2*Real.sqrt (-p.1.derivative.eval t))))

def Eigenvalues : Prop :=
  ∀ (p : Pair) (t : ℝ), p.1.eval t = 0 → p.1.derivative.eval t < 0 →
    ratio p (-1) t = (ratio p 1 t)⁻¹ ∧ ∀ σ ∈ signs,
      ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ u-l = σ*p.2.eval t ∧ u*l = -p.1.derivative.eval t ∧
        ratio p σ t = u/l ∧ fderiv ℝ (sector p σ) (t,0) (1,l) = l • ((1,l) : ℝ × ℝ) ∧
          fderiv ℝ (sector p σ) (t,0) (1,-u) = (-u) • ((1,-u) : ℝ × ℝ)

/-- u = |1/x|. A zero endpoint is allowed on a separatrix. All interiors are
strictly positive and satisfy the time-parametrized sector equation. -/
def Arc (p : Pair) (σ : ℝ) (B : ℝ → ℝ → Prop) (a b x y : ℝ) : Prop :=
  a < b ∧ ∃ u : ℝ → ℝ, u a = x ∧ u b = y ∧ ContinuousOn u (Icc a b) ∧
    (∀ t ∈ Ioo a b, 0 < u t) ∧
    ∀ t ∈ Icc a b, 0 ≤ u t ∧ B t (u t) ∧ (0 < u t →
      HasDerivWithinAt u (-p.1.eval t / u t - σ*p.2.eval t) (Icc a b) t)

/-- One cyclic piece, with a regular identification between times one and zero. -/
def Across (p : Pair) (σ : ℝ) (B : ℝ → ℝ → Prop) (i : Fin m) (a b x y : ℝ) : Prop :=
  if last i then ∃ u : ℝ, 0 < u ∧ Arc p σ B a 1 x u ∧ Arc p σ B 0 b u y
  else Arc p σ B a b x y

/-- Incoming and outgoing u-values at consecutive sections, the positive
coefficient C and the small multiplicative error. -/
structure Transit (m : ℕ) where
  incoming : Pair → ℝ → Vector m
  outgoing : Pair → ℝ → Vector m
  factor : Pair → ℝ → Vector m
  error : Pair → ℝ → Fin m → ℝ → ℝ

def offset (D : Transit m) (p : Pair) (σ : ℝ) (i : Fin m) : ℝ :=
  D.outgoing p σ i ^ 2 - D.incoming p σ (next i) ^ 2

def Separatrices (h : Pattern m) (s : Vector m) (D : Transit m) (p : Pair) : Prop :=
  Anchored h p ∧ ∀ σ ∈ signs, ∀ i,
    0 < D.incoming p σ i ∧ 0 < D.outgoing p σ i ∧
    Arc p σ (fun _ _ => True) (s i) (h.t i) (D.incoming p σ i) 0 ∧
    Across p σ (fun _ _ => True) i (h.t i) (s (next i)) 0 (D.outgoing p σ i)

def output (h : Pattern m) (D : Transit m) (p : Pair) (σ : ℝ) (i : Fin m) (y : ℝ) : ℝ :=
  offset D p σ i + D.factor p σ i * y ^ ratio p σ (h.t i) * (1+D.error p σ i y)

/-- y ≥ 0 is a change of the *squared* incoming height. The outgoing
difference may have either sign. The graph crossing the saddle has u > 0. -/
def Passage (h : Pattern m) (s : Vector m) (D : Transit m) (p : Pair)
    (σ : ℝ) (i : Fin m) (y : ℝ) (B : ℝ → ℝ → Prop) : Prop :=
  ∃ x v : ℝ, 0 < x ∧ 0 < v ∧ x^2 = D.incoming p σ i ^ 2 + y ∧
    v^2 = D.incoming p σ (next i) ^ 2 + output h D p σ i y ∧
    Across p σ B i (s i) (s (next i)) x v

def coords (d : ℕ) (p : Pair) : Coeff d :=
  (fun i => p.1.coeff i.val, fun i => p.2.coeff i.val)

/-- Analyticity on the linear subspace cut out by the node constraints. -/
def AnalyticParameter (d : ℕ) (h : Pattern m) (p : Pair) (f : Pair → ℝ) : Prop :=
  AnalyticWithinAt ℝ (fun v : Coeff d => f (dataPair v))
    {v | Anchored h (dataPair v)} (coords d p)

def nearby (h : Pattern m) (d : ℕ) (r : ℝ) (p : Pair) : Prop :=
  DegreeLE p d ∧ Anchored h p ∧ close p (starPair h) r

/-- Common parameter and distance radii. The relative derivative error tends to
zero uniformly, including ratios on both sides of one. -/
def Law (h : Pattern m) (s : Vector m) (D : Transit m) (d : ℕ) (r : ℝ) : Prop :=
  0 < r ∧ Sections h s ∧
  (∀ σ ∈ signs, ∀ i, offset D (starPair h) σ i = 0 ∧ D.factor (starPair h) σ i = 1) ∧
  (∀ p, nearby h d r p → Separatrices h s D p ∧ ∀ σ ∈ signs, ∀ i,
    AnalyticParameter d h p (fun q => offset D q σ i) ∧
    AnalyticParameter d h p (fun q => D.factor q σ i) ∧ 0 < D.factor p σ i ∧
    ∀ y ∈ Ioo 0 r, Passage h s D p σ i y (fun _ _ => True) ∧
      AnalyticAt ℝ (D.error p σ i) y ∧ 0 < deriv (output h D p σ i) y) ∧
  (∀ ε : ℝ, 0 < ε → ∃ δ ∈ Ioo 0 r, ∀ p, nearby h d r p → ∀ σ ∈ signs, ∀ i,
    ∀ y ∈ Ioo 0 δ, |D.error p σ i y| + |y * deriv (D.error p σ i) y| < ε) ∧
  ∀ ε : ℝ, 0 < ε → ∃ δ ∈ Ioo 0 r, ∀ p, nearby h d δ p → ∀ σ ∈ signs, ∀ i,
    ∀ y ∈ Ioo 0 δ, Passage h s D p σ i y (fun t u => |u - (|h.H.eval t|)| < ε)

/-- Lemma 5.2 in every fixed finite degree chart needed in §§5–6. -/
def Transition : Prop :=
  ∀ (m : ℕ) (h : Pattern m) (d : ℕ), Proper h → 2*m-1 ≤ d →
    ∃ s D r, Law h s D d r

end
end SmalePugh.Support.Saddles
end

module

public import SmalePugh.Support.Words
public import SmalePugh.Support.Signs
public import Mathlib.Algebra.Polynomial.Derivative

/-!
# Oriented half-interval maps and actual Abel coordinates (§3.2, §3.4)

The closed propositions are obligations for the proof stage. No proof is imported for them.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace SmalePugh.Support.Growth
@[expose] public section

/-- Left is true, right is false. sideSign is the sign of g there. -/
structure Layout where
  cut : ℝ
  leftSign : ℝ
  zone : Bool → Set ℝ

def sideSign (a : Layout) (left : Bool) : ℝ := if left then a.leftSign else -a.leftSign
def edge (left : Bool) : ℝ := if left then 0 else 1

def Layout.Fits (a : Layout) (g : Polynomial ℝ) : Prop :=
  a.cut ∈ Ioo (0 : ℝ) 1 ∧ a.leftSign ∈ signs ∧ ∀ left : Bool,
    IsOpen (a.zone left) ∧ OrdConnected (a.zone left) ∧ (a.zone left).Nonempty ∧
    a.zone left ⊆ uIoo (edge left) a.cut ∧
    ∀ t ∈ a.zone left, 0 < sideSign a left * g.eval t

def LayoutExists : Prop :=
  ∀ g : Polynomial ℝ, ChangesSign g ↔ ∃ a : Layout, a.Fits g

def orient (first : Bool) (a : Layout) (σ : ℝ) (left : Bool) : ℝ :=
  -(if first then 1 else σ) * sideSign a left

def inward (first : Bool) (a : Layout) (σ : ℝ) : Bool :=
  decide (0 < orient first a σ true)

def start (first : Bool) (a : Layout) (σ : ℝ) (left : Bool) : ℝ :=
  if inward first a σ then edge left else a.cut

def finish (first : Bool) (a : Layout) (σ : ℝ) (left : Bool) : ℝ :=
  if inward first a σ then a.cut else edge left

/-- The four labels are (σ,left) with σ = ±1. -/
abbrev Lists := ℝ → Bool → Word
abbrev Shots := ℝ → Bool → ℝ → ℝ
abbrev Chart := ℝ → ℝ → ℝ → ℝ

def length4 (w : Lists) : ℕ :=
  (w 1 true).length + (w 1 false).length + (w (-1) true).length + (w (-1) false).length

def FourWords (w : Lists) (q : ℕ) : Prop :=
  1 ≤ length4 w ∧ 2 ≤ q ∧ Even q ∧ ∀ σ ∈ signs, ∀ left, Admissible q (w σ left)

/-- Dynamics in the Z coordinate, plus the time-dependent inverse coordinate x(t,Z).
For the negative branch the derivative of x in Z has the opposite sign. -/
def Compatible (p : Pair) (F X : Chart) : Prop :=
  ∀ σ ∈ signs, (∀ z : ℝ, 0 < z → X σ 0 z = X σ 1 z) ∧
    ∀ t ∈ Icc (0 : ℝ) 1,
      InjOn (X σ t) (Ioi 0) ∧ ∀ z : ℝ, 0 < z →
        0 < σ * X σ t z ∧ DifferentiableAt ℝ (X σ t) z ∧ σ * deriv (X σ t) z < 0 ∧
        ∀ (b u : ℝ) (Z : ℝ → ℝ), b ∈ Icc (0 : ℝ) 1 → t ∈ uIcc b u →
          u ∈ Icc (0 : ℝ) 1 → Z t = z →
          HasDerivWithinAt Z (F σ t z) (uIcc b u) t →
          HasDerivWithinAt (fun s => X σ s (Z s)) (velocity p t (X σ t z)) (uIcc b u) t

/-- The map is defined on a neighborhood, even for a singleton input interval.
Every input gives an entire positive shot and a finite Abel graph. -/
def Shot (p : Pair) (F X : Chart) (σ b u : ℝ) (K : Set ℝ) (T : ℝ → ℝ) : Prop :=
  ∃ V : Set ℝ, IsOpen V ∧ K ⊆ V ∧ V ⊆ Ioi 0 ∧ AnalyticOnNhd ℝ T V ∧
    ∀ z ∈ V, 0 < deriv T z ∧ ∃ Z,
      Follows (F σ) b u z Z ∧ Z u = T z ∧ (∀ t ∈ uIcc b u, 0 < Z t) ∧
      Solves p b u (X σ b z) (fun t => X σ t (Z t))

def FourShots (first : Bool) (a : Layout) (p : Pair) (F X : Chart)
    (K : Set ℝ) (T : Shots) : Prop :=
  Compatible p F X ∧ ∀ σ ∈ signs, ∀ left, Shot p F X σ
    (start first a σ left) (finish first a σ left) K (T σ left)

def Approximates (first : Bool) (K : Set ℝ) (ε : ℝ) (T : Shots) (w : Lists) : Prop :=
  ∀ σ ∈ signs, ∀ left, CloseC1 K ε (T σ left) (run first (w σ left))

/-- Coordinate at the initial endpoint, distinguishing inward and outward shots. -/
def initial (first : Bool) (a : Layout) (X : Chart) (T : Shots) (σ z : ℝ) : ℝ :=
  X σ 0 (if inward first a σ then z else T σ true z)

/-- Exact gluing and multiplier for every match. Strict monotonicity of the maps
on the interval prevents duplicate initial values. -/
def Matches : Prop :=
  ∀ (first : Bool) (a : Layout) (p : Pair) (F X : Chart) (K : Set ℝ) (T : Shots),
    a.cut ∈ Ioo (0 : ℝ) 1 → PositiveInterval K → FourShots first a p F X K T →
    ∀ σ ∈ signs, let F₁ := T σ true
      let G₁ := T σ false
      let r := initial first a X T σ
      InjOn r K ∧ ∀ z ∈ K,
        (F₁ z = G₁ z ↔ r z ∈ closed p 0) ∧
        (F₁ z = G₁ z → HasDerivAt (ret p 0)
          (if inward first a σ then deriv F₁ z / deriv G₁ z else deriv G₁ z / deriv F₁ z) (r z)) ∧
        (z ∈ SimpleHits F₁ G₁ → r z ∈ branch p σ)

/-- The reciprocal and squared reciprocal charts of (3.3) on positive inputs. -/
def singleX (first : Bool) (H : Polynomial ℝ) (N t z : ℝ) : ℝ :=
  if first then Real.sqrt N / (z+H.eval t)
  else N / (2 * Real.sqrt (z + H.eval t ^ 2))

def singlePair (first : Bool) (g H : Polynomial ℝ) (N : ℝ) : Pair :=
  if first then (g, Polynomial.C (-1/Real.sqrt N) * H.derivative)
  else let P := Polynomial.C (2/N) * H
       (-P * (P.derivative+g),g)

def singleF (first : Bool) (g H : Polynomial ℝ) (N t z : ℝ) : ℝ :=
  -N * g.eval t * kernel first z (H.eval t)

def SingleLaw : Prop :=
  ∀ (first : Bool) (g H : Polynomial ℝ) (N : ℝ), 0 < N →
    (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ H.eval t) → H.eval 0 = H.eval 1 →
    (∀ z : ℝ, 0 < z → singleX first H N 0 z = singleX first H N 1 z) ∧
    ∀ b ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, ∀ (z : ℝ) (Z : ℝ → ℝ),
      Follows (singleF first g H N) b u z Z → (∀ t ∈ uIcc b u, 0 < Z t) →
      Solves (singlePair first g H N) b u (singleX first H N b z)
        (fun t => singleX first H N t (Z t)) ∧
      ∀ t ∈ uIcc b u, deriv (singleX first H N t) (Z t) < 0

def pairedF (g : Polynomial ℝ) (H : ℝ → Polynomial ℝ) (N : ℝ) : Chart :=
  fun σ t z => singleF true g (H σ) N t z

def pairedX (H : ℝ → Polynomial ℝ) (N : ℝ) : Chart :=
  fun σ t z => σ * singleX true (H σ) N t z

def coupledF (g : Polynomial ℝ) (U : ℝ → ℝ → ℝ) (l : ℝ → ℝ) : Chart :=
  fun σ t z => -2*σ*g.eval t / l σ * kernel false z (Real.sqrt (U σ t) / l σ)

def coupledX (U : ℝ → ℝ → ℝ) (l : ℝ → ℝ) : Chart :=
  fun σ t z => σ / Real.sqrt (U σ t + l σ ^ 2 * z)

def RationalPair (g P : Polynomial ℝ) : Pair := (-P * (P.derivative+g),g)

def referenceF (g P : Polynomial ℝ) (σ t u : ℝ) : ℝ :=
  2*P.eval t * (P.derivative.eval t + g.eval t) - 2*σ*g.eval t*Real.sqrt u

def PositiveLoop (P : Polynomial ℝ) : Prop :=
  P.eval 0 = P.eval 1 ∧ ∀ t ∈ Icc (0 : ℝ) 1, 0 < P.eval t

def References (g P : Polynomial ℝ) (U : ℝ → ℝ → ℝ) : Prop :=
  PositiveLoop P ∧ (∀ t ∈ Icc (0 : ℝ) 1, U 1 t = P.eval t ^ 2) ∧
    ∀ σ ∈ signs, U σ 0 = U σ 1 ∧ (∀ t ∈ Icc (0 : ℝ) 1, 0 < U σ t) ∧
      Follows (referenceF g P σ) 0 1 (U σ 0) (U σ)

def Realization (first : Bool) (g : Polynomial ℝ) (p : Pair) (F X : Chart) : Prop :=
  if first then (∃ (N : ℝ) (H : ℝ → Polynomial ℝ), 0 < N ∧
    (∀ σ ∈ signs, (H σ).eval 0 = (H σ).eval 1 ∧ ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (H σ).eval t) ∧
    H (-1) + H 1 = Polynomial.C (2 * (H 1).eval 0) ∧
    p = singlePair true g (H 1) N ∧ (∫ t in (0 : ℝ)..1, p.2.eval t) = 0 ∧
    F = pairedF g H N ∧ X = pairedX H N)
  else ∃ (P : Polynomial ℝ) (U : ℝ → ℝ → ℝ) (l : ℝ → ℝ),
    References g P U ∧ (∀ σ ∈ signs, 0 < l σ) ∧ p = RationalPair g P ∧
    F = coupledF g U l ∧ X = coupledX U l ∧
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : ℝ, 0 < z → P.eval t < (X 1 t z)⁻¹

/-- Lemma 3.4. One layout and cost constant for g, one equation for all four
words, with independent empty words allowed. -/
def Simultaneous : Prop :=
  ∀ g : Polynomial ℝ, ChangesSign g → ∃ (a : Layout) (C : ℕ), a.Fits g ∧ 0 < C ∧
    ∀ (first : Bool) (q : ℕ) (w : Lists), FourWords w q → ∀ K, PositiveInterval K →
    ∀ ε : ℝ, 0 < ε → ∃ (p : Pair) (F X : Chart) (T : Shots),
      (if first then p.2 else p.1).natDegree ≤ C * length4 w * q ∧
      Realization first g p F X ∧ FourShots first a p F X K T ∧ Approximates first K ε T w

end
end SmalePugh.Support.Growth
end

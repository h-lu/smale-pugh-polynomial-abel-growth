module

public import SmalePugh.Support.Formula

/-!
# Two analytic kernels and short compositions (§3.2–3.3)

The closed propositions are obligations for the proof stage. No proof is imported for them.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace SmalePugh.Support.Growth
@[expose] public section

/-- The first row prescribes A. The second prescribes B. -/
def kernel (first : Bool) (z h : ℝ) : ℝ :=
  if first then (z+h)⁻¹ else Real.sqrt (z+h^2) - h

abbrev Letter := ℝ × Polynomial ℝ
abbrev Word := List Letter

def Profile (Q : Polynomial ℝ) : Prop :=
  0 < Q.natDegree ∧ Even Q.natDegree ∧ ∀ v, 0 ≤ Q.eval v

def Admissible (m : ℕ) (w : Word) : Prop :=
  ∀ a ∈ w, 0 < a.1 ∧ Profile a.2 ∧ a.2.natDegree ≤ m

/-- A path between two infinite time limits, in the positive half-line. -/
def Elementary (first : Bool) (a : Letter) (z y : ℝ) : Prop :=
  ∃ X : ℝ → ℝ, Tendsto X atBot (𝓝 z) ∧ Tendsto X atTop (𝓝 y) ∧
    ∀ v, 0 < X v ∧ HasDerivAt X (a.1 * kernel first (X v) (a.2.eval v)) v

def step (first : Bool) (a : Letter) (z : ℝ) : ℝ :=
  open Classical in if h : ∃ y, Elementary first a z y then h.choose else 0

/-- The first listed motion acts first. -/
def run (first : Bool) (w : Word) (z : ℝ) : ℝ :=
  w.foldl (fun x a => step first a x) z

def SimpleHits (F G : ℝ → ℝ) : Set ℝ :=
  {z | 0 < z ∧ F z = G z ∧ DifferentiableAt ℝ F z ∧ DifferentiableAt ℝ G z ∧
    deriv F z ≠ deriv G z}

/-- Existence and uniqueness at the two infinities, finite output, analytic dependence. -/
def ElementaryLaw : Prop :=
  ∀ first : Bool,
    (∀ (a : Letter) (z : ℝ), 0 < a.1 → Profile a.2 → 0 < z →
      (∀ y, Elementary first a z y ↔ y = step first a z) ∧ z < step first a z ∧
      AnalyticAt ℝ (step first a) z ∧ 0 < deriv (step first a) z) ∧
    (∀ (m : ℕ) (w : Word) (z : ℝ), Admissible m w → 0 < z →
      AnalyticAt ℝ (run first w) z ∧ 0 < deriv (run first w) z ∧ z ≤ run first w z) ∧
    ∀ q : ℕ, 2 ≤ q → Even q → ∀ z : ℝ, 0 < z →
      AnalyticAt ℝ (fun p : ℝ × (Fin (q+1) → ℝ) × ℝ =>
        step first (p.1, Polynomial.X^q + poly p.2.1) p.2.2) (0, 0, z)

/-- A locally analytic expansion at zero speed. Physical motions are required only
for positive speed. The analytic continuations equal the identity at zero. -/
def Leading (U V : ℝ → ℝ → ℝ) (p : ℕ) (f : ℝ → ℝ) : Prop :=
  ∀ z : ℝ, 0 < z → ∃ A B E : ℝ × ℝ → ℝ,
    AnalyticAt ℝ A (0,z) ∧ AnalyticAt ℝ B (0,z) ∧ AnalyticAt ℝ E (0,z) ∧
    ∀ᶠ w in 𝓝 ((0,z) : ℝ × ℝ),
      A (0,w.2) = w.2 ∧ B (0,w.2) = w.2 ∧
      (0 < w.1 → A w = U w.1 w.2 ∧ B w = V w.1 w.2) ∧
      A w - B w = w.1^p * (f w.2 + w.1 * E w)

def Represents (first : Bool) (J m p : ℕ) (f : ℝ → ℝ) : Prop :=
  0 < p ∧ ∃ a b : ℝ → Word,
    (∀ᶠ u in 𝓝[>] (0 : ℝ), Admissible m (a u) ∧ Admissible m (b u) ∧
      (a u).length ≤ J ∧ (b u).length ≤ J) ∧
    Leading (fun u => run first (a u)) (fun u => run first (b u)) p f

def κ (first : Bool) : ℝ := if first then 1 else 1/2
def exponent (first : Bool) (j q : ℕ) : ℝ :=
  (if first then -3 else -1) + κ first * j / q

/-- The perturbing profile has even exponent j−1. Both maps move forward. -/
def ElementaryPowers : Prop :=
  ∀ (first : Bool) (j q : ℕ), 2 ≤ q → Even q → Odd j → j < q → ∃ speed : ℝ, 0 < speed ∧
    Leading (fun u => step first (speed*u, Polynomial.X^q))
      (fun u => step first (speed*u, Polynomial.X^q + Polynomial.C u * Polynomial.X^(j-1)))
      2 (fun z => z ^ (1 + exponent first j q))

def lie (f g : ℝ → ℝ) (z : ℝ) : ℝ := f z * deriv g z - g z * deriv f z

/-- Operations on forward words include the cost of making a bracket without inverses. -/
def WordOperations : Prop :=
  ∀ (first : Bool) (J L m p s : ℕ) (f g : ℝ → ℝ), Represents first J m p f →
    (∀ c : ℝ, Represents first J m p (fun z => c*f z)) ∧
    (Represents first L m p g → Represents first (J+L) m p (f+g)) ∧
    (s ≤ p → Represents first L m s g →
      Represents first (2^(s+1)*(J+L)) m (p+s) (lie f g))

/-- Binary multiplication via three shifts, for the full rational formula. -/
def EncodeFormula : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ (first : Bool) (s : Shape) (f : Polynomial ℚ), WellFormed s → Formula n s f →
    let h : ℕ := ⌈Real.sqrt n⌉₊
    let L := 3*h+4
    ∃ (β : ℝ) (P J m : ℕ), 2^n < P ∧ 0 < J ∧ 2 ≤ m ∧ Even m ∧
      Real.log J ≤ Real.log (S s) + C * R s * h ∧
      Real.log m ≤ C * ((n : ℝ)/h + h * Real.log (2*(h : ℝ))) ∧
      ∀ ν ∈ ({-1,0,1} : Set ℝ), Represents first J m (2*L*R s)
        (fun z => z ^ (1 + R s * β + κ first * ν) * evalQ f (z ^ (κ first / P)))

/-- Lemma 3.3. The same asymptotic constant can be used for both kernels. -/
def ShortWords : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ first : Bool,
    ∃ (J m : ℕ) (w v : Word), 0 < J ∧ 2 ≤ m ∧ Even m ∧
      w.length ≤ J ∧ v.length ≤ J ∧ Admissible m w ∧ Admissible m v ∧
      Real.log ((J : ℝ) * m) ≤ C * cost n ∧
      ↑(2^n - 1 : ℕ) ≤ (SimpleHits (run first w) (run first v)).encard

/-- Disjoint simple brackets persist on a common compact positive interval. -/
def Persist : Prop :=
  ∀ (F G : ℝ → ℝ) (N : ℕ), AnalyticOnNhd ℝ F (Ioi 0) → AnalyticOnNhd ℝ G (Ioi 0) →
    ↑N ≤ (SimpleHits F G).encard → ∃ K : Set ℝ, PositiveInterval K ∧
      ∃ ε : ℝ, 0 < ε ∧ ∃ I : Fin N → ℝ × ℝ, Separated I ∧
        (∀ i, Icc (I i).1 (I i).2 ⊆ K ∧ SimpleBracket (F-G) (I i)) ∧
        ∀ f g, CloseC1 K ε f F → CloseC1 K ε g G →
          ∀ i, ∃ z ∈ Ioo (I i).1 (I i).2, z ∈ SimpleHits f g

end
end SmalePugh.Support.Growth
end

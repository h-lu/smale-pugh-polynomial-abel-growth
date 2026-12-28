module

public import SmalePugh.Support.Core

/-!
# The arithmetic input and the degree conversion (§3.3, Many Lemma 2.1)

The closed propositions are obligations for the proof stage. No proof is imported for them.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace SmalePugh.Support.Growth
@[expose] public section

/-- One pair (k,r) for each level, listed from the root to the leaves. -/
abbrev Shape := List (ℕ × ℕ)

def WellFormed (s : Shape) : Prop :=
  ∀ a ∈ s, 1 ≤ a.1 ∧ ∃ e : ℕ, a.2 = 2^e

def S (s : Shape) : ℕ := (s.map Prod.fst).prod
def R (s : Shape) : ℕ := (s.map Prod.snd).prod

/-- Each occurrence has its own subtree of the same remaining shape. Constants
and zero are permitted. This recursive predicate has no circuit-sharing discount. -/
def Formula (n : ℕ) : Shape → Polynomial ℚ → Prop
  | [], f => ∃ (a : ℕ) (c : ℚ), a < 2^n ∧ f = Polynomial.C c * Polynomial.X ^ a
  | (k,r) :: s, f =>
      ∃ (c : Fin k → ℚ) (g : Fin k → Fin r → Polynomial ℚ),
        (∀ i j, Formula n s (g i j)) ∧ f = ∑ i, Polynomial.C (c i) * ∏ j, g i j

/-- Fₙ in (3.6). Both signs and weights are exact rational constants. -/
def gaussian (n : ℕ) : Polynomial ℚ :=
  ∑ a ∈ Finset.range (2^n),
    Polynomial.C ((-1 : ℚ)^a / 4^(a^2)) * Polynomial.X ^ a

def evalQ (f : Polynomial ℚ) (x : ℝ) : ℝ := f.eval₂ (algebraMap ℚ ℝ) x
def cost (n : ℕ) : ℝ := (n : ℝ) / Real.sqrt (Real.log n)

/-- External Many Lemma 2.1. This is a proof obligation in its own right.
R^4 ≤ n is the integral form of R ≤ n^(1/4). -/
def Many : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∃ s : Shape, WellFormed s ∧
    Formula n s (gaussian n) ∧ Real.log (S s) ≤ C * cost n ∧ R s ^ 4 ≤ n

/-- Term dominance at all the samples and the separate simple-root conclusion. -/
def GaussianRoots : Prop :=
  ∀ n : ℕ, let f := evalQ (gaussian n)
    (∀ j : ℕ, j < 2^n → 0 < (-1 : ℝ)^j * f (16^j)) ∧
    (∀ j : ℕ, j + 1 < 2^n → ∃! x : ℝ, x ∈ Ioo ((16 : ℝ)^j) (16^(j+1)) ∧ f x = 0) ∧
    (∀ x : ℝ, f x = 0 → 0 < x ∧ deriv f x ≠ 0) ∧
    {x | f x = 0}.encard = ↑(2^n - 1 : ℕ)

/-- The choice of formula size for an available degree d. -/
def size (c : ℝ) (d : ℕ) : ℕ :=
  ⌊c * Real.log d * Real.sqrt (Real.log (Real.log d))⌋₊

/-- The absolute logarithmic cost constant is fixed first. Arbitrary fixed
multiplicative overheads (including dependence on g) affect only the threshold. -/
def DegreeConversion : Prop :=
  ∀ C : ℝ, 0 < C → ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c : ℝ, 0 < c → c < c₀ * Real.log 2 →
    ∀ M : ℝ, 0 < M → ∀ n₀ : ℕ, ∀ᶠ d : ℕ in atTop, let n := size c₀ d
      n₀ ≤ n ∧ M * Real.exp (C * cost n) ≤ d ∧
      growth c d < ↑(2^n - 1 : ℕ)

/-- Natural floors and ceilings in the strict and weak real thresholds. -/
def Thresholds : Prop :=
  ∀ (d : ℕ) (c C : ℝ) (N : ℕ∞),
    (growth c d < N ↔ ∃ k : ℕ, ↑k ≤ N ∧
      (d : ℝ) ^ (c * Real.sqrt (Real.log (Real.log d))) < k) ∧
    ((⌈2 * (d : ℝ) - C * Real.sqrt d⌉₊ : ℕ∞) ≤ N ↔
      ∃ k : ℕ, ↑k ≤ N ∧ 2 * (d : ℝ) - C * Real.sqrt d ≤ k)

end
end SmalePugh.Support.Growth
end

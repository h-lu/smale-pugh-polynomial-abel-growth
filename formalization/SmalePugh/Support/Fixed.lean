module

public import SmalePugh.Support.Cluster

/-!
# The local fixed lines and interlacing obstructions (§9.4)

The closed propositions are obligations for the proof stage. No proof is imported for them.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace SmalePugh.Support.Cubic
@[expose] public section

open Polynomial

def Line (g f : Polynomial ℝ) : Prop := ∃ c : ℝ, f = C c*g
def Direction (g : Polynomial ℝ) : Prop := g ≠ 0 ∧ g.natDegree ≤ 3
def InPlane (g : Polynomial ℝ) : Prop :=
  ∃ x y : ℝ, g = C x*Qstar.derivative + C y*L.derivative

def realPart (p : Pair) (ρ : ℝ) : Set ℝ := {r ∈ realDomain p | |r| < ρ}
def nonzeroMass (p : Pair) : ℕ∞ := zeros (D p) {r ∈ realDomain p | r ≠ 0}

def SevenReal (p : ℕ → Pair) : Prop :=
  (∀ n, NormalizedNoncenter (p n)) ∧
  ∀ ρ : ℝ, 0 < ρ → ∀ᶠ n in atTop, 7 ≤ zeros (D (p n)) (realPart (p n) ρ)

/-- Conjugation supplies the eighth real root near zero. It need not be inside
the varying open interval that witnessed seven at an individual index. -/
def RealCompletion : Prop :=
  ∀ p, SevenReal p → ∃ (l : ℕ → ℕ) (r : ℕ → Tuple), StrictMono l ∧ Cluster (p ∘ l) r

def fixedLeading : Polynomial ℝ := X^3-C (10/3)*X^2+C (58/15)*X-C (8/5)

def fixedA (l b d : ℝ) : Polynomial ℝ :=
  X^5*fixedLeading+C l*X^3+C b*X^2+C d

def fixedB (r s t : ℝ) : Polynomial ℝ :=
  X^4*fixedLeading+C r*X^3+C s*X+C t

def testA := fixedA (1/100) (1/10^4) (-1/10^10)
def testB : Polynomial ℝ := X*(X^3*(X^2-1)*(X^2-4)+C (1/10)*X^2-C (1/10^6))

/-- Real factorizations count repetitions. -/
def Interlacing : Prop :=
  (∀ l b d : ℝ, ∀ x : Tuple, fixedA l b d ≠ rootPoly x) ∧
  ∀ r s t : ℝ, ∀ x : Fin 7 → ℝ, fixedB r s t ≠ ∏ i, (X-C (x i))

/-- On a fixed line the only possible seven-real degeneration uses B ∈ ℝ L'. -/
def ForcedDirection : Prop :=
  ∀ g, Direction g → ∀ p, SevenReal p →
    (¬ ∀ n, Line g (p n).1) ∧ ((∀ n, Line g (p n).2) → Line L.derivative g)

/-- Proposition 9.4. The first two bounds include the divided origin.
The exceptional B row removes it only after requiring it to be a zero. -/
def FixedLines : Prop :=
  (∀ g, Direction g → ∃ ρ : ℝ, 0 < ρ ∧ ∀ p, NormalizedNoncenter p →
    (Line g p.1 → zeros (D p) (realPart p ρ) ≤ 6) ∧
    (Line g p.2 → ¬ Line L.derivative g → zeros (D p) (realPart p ρ) ≤ 6) ∧
    (Line g p.2 → Line L.derivative g → D p 0 = 0 ∧
      zeros (D p) {r ∈ realPart p ρ | r ≠ 0} ≤ 7)) ∧
  ∀ ε : ℝ, 0 < ε →
    (∃ p, NormalizedNoncenter p ∧ Line Qstar.derivative p.1 ∧ Realizes p (-1) 3 3 ∧
      (simpleNear p 1 ε).encard = 3 ∧ (simpleNear p (-1) ε).encard = 3 ∧ D p 0 ≠ 0) ∧
    (∃ p, NormalizedNoncenter p ∧ Line L.derivative p.2 ∧ Realizes p (-1) 3 4 ∧
      (simpleNear p 1 ε).encard = 3 ∧ (simpleNear p (-1) ε).encard = 4 ∧
      analyticOrderAt (D p) 0 = 1)

end
end SmalePugh.Support.Cubic
end

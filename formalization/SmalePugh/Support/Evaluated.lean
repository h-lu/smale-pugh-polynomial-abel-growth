module

public import SmalePugh.Support.Explicit

/-!
# Independent checks at the evaluated rational scale (PROOF-MAP, lines 80–91)

The closed propositions are obligations for the proof stage. No proof is imported for them.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace SmalePugh.Support.Cubic.Evaluated
@[expose] public section

open Polynomial

/-- Inverse recurrence on either time interval. -/
def transport (p : Pair) (a : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, _ => 1
  | j+2, t => ∫ s in a..t,
    -((j:ℝ)+1)*p.2.eval s*transport p a (j+1) s - j*p.1.eval s*transport p a j s

def clears (d : ℕ) (g : Polynomial ℝ) : Prop :=
  ∀ n, ∃ b : ℤ, (d : ℝ) * g.coeff n = b

def denom (d : ℕ) : ℕ := d * ((List.range 72).map Nat.succ).foldl Nat.lcm 1

/-- Clearing before integration is valid at all eighteen steps. Time
substitution preserves the endpoint coefficients for all orders. -/
def IntegerJets : Prop :=
  ∀ p : Pair, DegreeLE p 3 →
    (∀ d : ℕ, 0 < d → clears d p.1 → clears d p.2 → ∀ a ∈ ({-1,0} : Set ℝ),
      ∀ j ∈ Icc (1 : ℕ) 19, ∃ g : Polynomial ℤ, g.natDegree ≤ 4*(j-1) ∧
        ∀ t : ℝ, g.eval₂ (algebraMap ℤ ℝ) t = (denom d : ℝ)^(j-1)*transport p a j t) ∧
    ∀ j : ℕ, transport p (-1) j = jet p j ∧
      transport (toUnit p.1,toUnit p.2) 0 j 1 = jet p j 1

/-- Only used on cubics. This auxiliary sum differs from the normalization norm. -/
def l₁ (f : Polynomial ℝ) : ℝ := ∑ k ∈ Finset.range 4, |f.coeff k|
def ratio (p : Pair) : ℝ := p.2.coeff 2 / p.1.coeff 2
def errB (p : Pair) : Polynomial ℝ := p.2 - C (ratio p)*p.1
def factor (p : Pair) : ℝ := -(errB p).coeff 3 / 4
def refA (p : Pair) : Polynomial ℝ := p.1 - C (mean p.1)
def refB (p : Pair) : Polynomial ℝ := C (ratio p)*refA p
def error (p : Pair) : ℝ := max |mean p.1| (l₁ (p.2-refB p))

def tail (p : Pair) (r : ℝ) : ℝ :=
  20 * error p * (r/outerR)^18 / (1-r/outerR)

def truncation (p : Pair) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range 18, (jet p (k+2) 1 : ℂ)*z^k

/-- The bound on the actual divided inverse and the analytic remainder
must be justified independently of the finite coefficient checks. -/
def Remainder : Prop :=
  ∀ p : Pair, DegreeLE p 3 → l₁ p.1 ≤ 21 → l₁ (refA p) ≤ 21 →
    l₁ p.2 ≤ 1 → l₁ (refB p) ≤ 1 →
    Center (refA p,refB p) (-1) ∧ AnalyticOnNhd ℂ (I p) (disc outerR) ∧
    (∀ z ∈ disc outerR, (backward p 1 z).Nonempty ∧ ‖I p z‖ ≤ 20*error p) ∧
    ∀ r ∈ Ico (0 : ℝ) outerR, ∀ z ∈ disc r, ‖I p z-truncation p z‖ ≤ tail p r

/-- Direct comparisons at δ = 10⁻¹⁶⁰. The normalizing coefficient here
is J₁₀(1) of the given pair. No zero count is assumed. -/
def Margins : Prop :=
  ∀ i j f, Target i j f → let δ := deltaMax
    let p := explicitPair f δ
    let a := jet p 10 1
    p.1.coeff 2 ≠ 0 ∧ factor p ≠ 0 ∧ a ≠ 0 ∧
    l₁ p.1 ≤ 21 ∧ l₁ (refA p) ≤ 21 ∧ l₁ p.2 ≤ 1 ∧ l₁ (refB p) ≤ 1 ∧
    |ratio p| ≤ 10^5*δ ∧ |mean p.1 / factor p| ≤ 1/10^400 ∧
    l₁ (C ((factor p)⁻¹) * errB p - L.derivative) ≤ 1/10^400 ∧
    l₁ (p.1-Qstar.derivative) < 10^8*δ^2 ∧ l₁ p.2 < 10^8*δ ∧
    (jet p 2 1 = 0 ↔ Odd (i+j)) ∧
    (∑ k ∈ (Finset.range 18).erase 8, |jet p (k+2) 1| * radius^k) + tail p radius <
      |a| * radius^8 ∧
    (∑ k ∈ Finset.range 18, |jet p (k+2) 1*δ^k - a*δ^8*f.coeff k| * 32^k) +
      tail p (32*δ) < |a| * δ^8/10^35

end
end SmalePugh.Support.Cubic.Evaluated
end

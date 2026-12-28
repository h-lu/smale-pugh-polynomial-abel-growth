module

public import SmalePugh.Support.Inverse

/-!
# Divided jets, the full center set and common radius (§7.2–7.3)

The closed propositions are obligations for the proof stage. No proof is imported for them.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace SmalePugh.Support.Cubic
@[expose] public section

open Polynomial

def d₀ (x : Chart) : ℝ := 49*x 3^2 - x 2^2
def obstruction (l w : ℝ) : ℝ :=
  2919597*l^6 - 120598016*l^4*w^2 + 535052217*l^2*w^4 + 22286182842*w^6

/-- Algebraic checks in the indicated order of specialization, using the
analytically continued K even on ℓβ = 0. -/
def Coefficients : Prop :=
  (∀ l w : ℝ, (l,w) ≠ 0 → 0 < obstruction l w) ∧
  ∀ x : Chart, x.valid → let p := x.data
    jet p 2 1 = -2*x 8 ∧ jet p 3 1 = 4*x 8^2 - 2*x 7 ∧
    (x 7 = 0 → x 8 = 0 → jet p 4 1 = 8*x 2*x 6/15 ∧
      (x 6 = 0 →
        (∀ j : ℕ, 2 ≤ j → (jet p j 1 : ℂ) = x 2*x.beta*K x j) ∧
        K x 5 = ((-1024*x 4/169785 : ℝ) : ℂ) ∧
        (x 4 = 0 →
          K x 6 = ((512*(21*x 0^2*d₀ x-13*x 5)/2207205 : ℝ) : ℂ) ∧
          (x 5 = 21*x 0^2*d₀ x/13 →
            K x 7 = ((2048*x 0/1324007685 *
              (4199*d₀ x*x 1+224*x 0^2*x 3*(95*x 2^2-3381*x 3^2)) : ℝ) : ℂ) ∧
            (x 0 ≠ 0 → K x 7 = 0 → (x 2,x 3) ≠ 0 →
              d₀ x ≠ 0 ∧ K x 8 = ((-32768*x 0^4*obstruction (x 2) (x 3) /
                (54800867226105*d₀ x) : ℝ) : ℂ))) ∧
          (x 0 = 0 → x 5 = 0 →
            K x 8 = ((256*x 1^2*d₀ x/105105 : ℝ) : ℂ) ∧ K x 9 = 0 ∧
            K x 10 = ((-1024*x 1^3*x 3*(819*x 3^2-19*x 2^2)/415701 : ℝ) : ℂ)))))

/-- Lemma 7.1. The two primitives cannot both vanish. -/
def JetTest : Prop :=
  ∀ x : Chart, x.valid → x 7 = 0 → x 8 = 0 → x 6 = 0 → (x.P,x.Q) ≠ 0 →
    (∃ j ∈ Icc (5 : ℕ) 10, K x j ≠ 0) ∧
    ((∀ j ∈ Icc (5 : ℕ) 8, K x j = 0) → x.extreme ∧ K x 9 = 0 ∧ K x 10 ≠ 0)

/-- Exactly the odd and proportional zero-mean families, in all charts. -/
def Centers : Prop :=
  ∀ x : Chart, x.valid →
    (Center x.data (-1) ↔ x 7 = 0 ∧ x 8 = 0 ∧ (x 2 = 0 ∨ x 6 = 0 ∧ x.beta = 0)) ∧
    (Center x.data (-1) ↔ x.delta = 0) ∧
    (¬ Center x.data (-1) → 0 < x.delta)

/-- This eight concerns the undivided displacement *at zero*. -/
def OriginOrder : Prop :=
  (∀ p : Pair, DegreeLE p 3 → ¬ Center p (-1) →
    analyticOrderAt (displacement p (-1)) (0 : ℝ) ≤ 8 ∧ analyticOrderAt (D p) 0 ≤ 6) ∧
  let p := fromPQ M (C (-21/13)*L) 0 0
  p.1.natDegree = 3 ∧ p.2.natDegree = 2 ∧ ¬ Center p (-1) ∧
    analyticOrderAt (displacement p (-1)) (0 : ℝ) = 8

/-- Holomorphic convergence on a fixed closed disc. -/
def LimitOn (ρ : ℝ) (f : ℕ → ℂ → ℂ) (F : ℂ → ℂ) : Prop :=
  0 < ρ ∧ AnalyticOnNhd ℂ F (disc ρ) ∧
    (∀ᶠ n in atTop, AnalyticOnNhd ℂ (f n) (disc ρ)) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ z ∈ disc ρ, ‖f n z-F z‖ < ε

def dividedBy (f : Pair → ℂ → ℂ) (u : ℕ → Chart) (n : ℕ) (z : ℂ) : ℂ :=
  f (u n).data z / ((u n).delta : ℂ)

/-- At any center or noncenter limit, at least one normalized jet survives.
Taking a subsequence is part of the conclusion. -/
def CompactDivision : Prop :=
  ∀ p : ℕ → Pair, (∀ n, NormalizedNoncenter (p n)) →
    ∃ (l : ℕ → ℕ) (u : ℕ → Chart) (x : Chart) (F G : ℂ → ℂ) (ρ : ℝ),
      StrictMono l ∧ (∀ n, (u n).valid ∧ (u n).data = p (l n) ∧ 0 < (u n).delta) ∧
      Tendsto u atTop (𝓝 x) ∧ x.valid ∧ Normalized x.data ∧
      LimitOn ρ (dividedBy I u) F ∧ LimitOn ρ (dividedBy DC u) G ∧
      analyticOrderAt F 0 = analyticOrderAt G 0 ∧ analyticOrderAt G 0 ≤ 8

/-- Coalescence counts complex multiplicities. -/
def Shrinking (p : ℕ → Pair) (k : ℕ) : Prop :=
  ∃ ρ : ℕ → ℝ, Tendsto ρ atTop (𝓝[>] 0) ∧
    ∀ᶠ n in atTop, Extension (p n) (ρ n) ∧ ↑k ≤ zeros (DC (p n)) (disc (ρ n))

def ExtremalLimit (u : ℕ → Chart) (x : Chart) : Prop :=
  Tendsto u atTop (𝓝 x) ∧ x.valid ∧ x.extreme ∧ Normalized x.data ∧
  x 6 = 0 ∧ x 7 = 0 ∧ x 8 = 0 ∧
  (∀ i ∈ ({6,7,8} : Set (Fin 9)),
    Tendsto (fun n => u n i / (u n).delta) atTop (𝓝 0)) ∧
  ∃ c : ℝ, c ≠ 0 ∧ Tendsto (fun n => (u n).beta / (u n).delta) atTop (𝓝 c)

/-- Proposition 7.2. Seven force the extreme stratum and *order eight*
in the limiting divided germs. This does not assert eight complex roots inside
the particular moving discs that witnessed seven. -/
def CommonRadius : Prop :=
  (∃ ρ : ℝ, 0 < ρ ∧ ∀ p, NormalizedNoncenter p → Extension p ρ ∧
    zeros (DC p) (disc ρ) ≤ 8) ∧
  ∀ p : ℕ → Pair, (∀ n, NormalizedNoncenter (p n)) → Shrinking p 7 →
    ∃ (l : ℕ → ℕ) (u : ℕ → Chart) (x : Chart) (F G : ℂ → ℂ) (ρ : ℝ),
      StrictMono l ∧ (∀ n, (u n).valid ∧ (u n).data = p (l n) ∧ 0 < (u n).delta) ∧
      ExtremalLimit u x ∧ LimitOn ρ (dividedBy I u) F ∧ LimitOn ρ (dividedBy DC u) G ∧
      analyticOrderAt F 0 = 8 ∧ analyticOrderAt G 0 = 8 ∧ Shrinking (p ∘ l) 8

end
end SmalePugh.Support.Cubic
end

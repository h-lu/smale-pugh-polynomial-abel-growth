module

public import SmalePugh.Support.Nodes

/-!
# Two scales, Hermite data and the negative reference (Appendix B.1–B.2)

The closed propositions are obligations for the proof stage. No proof is imported for them.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace SmalePugh.Support.Growth.Negative
@[expose] public section

open Polynomial

/-- K is the large parameter, m = 2h with h = q+2. -/
def ell (m : ℕ) (K σ : ℝ) : ℝ :=
  if σ = 1 then K ^ (-1 / ((m : ℝ)-1)) else K ^ (-3 / (2*((m : ℝ)-2)))

def WidthLaws : Prop :=
  ∀ (m : ℕ) (K : ℝ), 2 < m → 0 < K →
    K * ell m K 1 ^ m = ell m K 1 ∧
    K ^ (3/2 : ℝ) * ell m K (-1) ^ m = ell m K (-1) ^ 2

/-- All negative slots in time order. The list may be empty. -/
structure Model (L k : ℕ) where
  q : ℕ
  g : Polynomial ℝ
  a : Layout
  d : Nodes L
  neg : Fin k → Fin L
  H₀ : Polynomial ℝ
  H₁ : Polynomial ℝ
  c : ℝ

variable {L k : ℕ}
abbrev Params (k : ℕ) := Fin (k+1) → ℝ

def m (b : Model L k) := 2 * (b.q+2)
def H (b : Model L k) (χ l : ℝ) := C χ * (b.H₀ + C l * b.H₁)
def G (b : Model L k) (χ l t : ℝ) := ∫ s in (0 : ℝ)..t, b.g.eval s * (H b χ l).eval s
def coeffAt (f : Polynomial ℝ) (t : ℝ) (j : ℕ) : ℝ := (f.comp (X+C t)).coeff j

def leading (b : Model L k) (χ l : ℝ) (i : Fin L) : ℝ :=
  coeffAt (H b χ l) (b.d i).t (m b)

/-- The mass separation (B.4) and exact vanishing at the assigned locations. -/
def Setup (b : Model L k) (M : ℕ) (w : Lists) : Prop :=
  FourWords w b.q ∧ L = length4 w ∧ b.a.Fits b.g ∧ Assigned false b.a w b.d ∧
  (∀ i s, 0 < (b.d i).letter.2.eval s) ∧
  StrictMono b.neg ∧ (∀ i, (b.d i).σ = -1 ↔ i ∈ range b.neg) ∧
  b.H₀.natDegree ≤ M*L*m b ∧ b.H₁.natDegree ≤ M*L*m b ∧
  ∀ χ : ℝ, 0 < χ →
    G b χ 0 1 = 0 ∧ deriv (fun l => G b χ l 1) 0 ≠ 0 ∧
    (∀ i, 0 < (b.d i).σ * (χ*b.c + 2*G b χ 0 (b.d i).t)) ∧
    ∀ᶠ l in 𝓝 (0 : ℝ), let f := H b χ l
      f.eval 0 = f.eval 1 ∧ 0 < f.eval 0 ∧
      (∀ i, Jet (m b) (b.d i).t f 0 ∧ 0 < leading b χ l i) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, (∀ i, (b.d i).t ≠ t) → 0 < f.eval t

def StrictProfiles (w : Lists) : Prop :=
  ∀ σ ∈ signs, ∀ left, ∀ x ∈ w σ left, ∀ s, 0 < x.2.eval s

/-- A positive constant addition changes neither degree nor length. -/
def raise (δ : ℝ) (w : Lists) : Lists :=
  fun σ left => (w σ left).map (fun x => (x.1,x.2+C δ))

def PositiveProfiles : Prop :=
  ∀ (w : Lists) (q : ℕ), FourWords w q → ∀ K, PositiveInterval K → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), FourWords (raise δ w) q ∧ StrictProfiles (raise δ w) ∧
      length4 (raise δ w) = length4 w ∧
      Approximates false K ε (fun σ left => run false (raise δ w σ left)) w

/-- The mass parameter χ has been factored out. M depends only on g and its layout. -/
def MassSupply : Prop :=
  ∀ (g : Polynomial ℝ) (a : Layout), a.Fits g → ∃ M : ℕ, 0 < M ∧
    ∀ (w : Lists) (q : ℕ), FourWords w q → StrictProfiles w →
      ∃ (k : ℕ) (b : Model (length4 w) k), b.a = a ∧ b.g = g ∧ b.q = q ∧ Setup b M w

/-- First k coordinates are Rᵢ², the last is the mass adjustment parameter. -/
def central (b : Model L k) (χ : ℝ) : Params k :=
  Fin.snoc (fun i : Fin k => -2 * (χ*b.c + 2*G b χ 0 (b.d (b.neg i)).t)) 0

def minusProfile (b : Model L k) (χ K : ℝ) (p : Params k) (i : Fin k) : Polynomial ℝ :=
  let x := b.d (b.neg i)
  let s := argument false b.g b.a x (ell (m b) K (-1))
  let c := Real.sqrt (2 * Real.sqrt (p i.castSucc) * leading b χ (p (Fin.last k)) (b.neg i)
    * width false b.g x ^ m b)
  C (ell (m b) K (-1)) * (x.letter.2.comp s + C c * s^(b.q+2))

/-- J has Lm+2 free coefficients. The derivative prescription is modulo order m−1. -/
def Jets (b : Model L k) (χ K : ℝ) (p : Params k) (P : Polynomial ℝ) : Prop :=
  (∃ J : Polynomial ℝ, J.natDegree ≤ L*m b+1 ∧ J.eval 0 = 0 ∧ J.eval 1 = 0 ∧
    P = C K * H b χ (p (Fin.last k)) + J) ∧
  (∀ i, (b.d i).σ = 1 → let l := ell (m b) K 1
    Jet (m b) (b.d i).t P (C l * localQ false b.g b.a (b.d i) l)) ∧
  ∀ i : Fin k, let t := (b.d (b.neg i)).t
    let A := minusProfile b χ K p i
    let v := Real.sqrt K * Real.sqrt (p i.castSucc)
    0 < p i.castSucc ∧ P.eval t = v ∧
      Jet (m b-1) t (P.derivative + b.g) (C v⁻¹ * A * (A.derivative - b.g))

/-- The two negative-node expansions (B.7) and tracking (B.9), uniformly on
fixed scaled windows. The real shot is positive across the entire neighborhood. -/
def Tracking (b : Model L k) (χ : ℝ) (B : Set (Params k)) : Prop :=
  ∀ i : Fin k, let t := (b.d (b.neg i)).t
    ∃ r c : ℝ, 0 < r ∧ 0 < c ∧ Icc (t-r) (t+r) ⊆ Ioo (0 : ℝ) 1 ∧
    ∀ D ε : ℝ, 0 < D → 0 < ε → ∀ᶠ K : ℝ in atTop, ∀ p ∈ B, ∀ P, Jets b χ K p P →
      let l := ell (m b) K (-1)
      let A := minusProfile b χ K p i
      D*l < r ∧ ∃ U : ℝ → ℝ, U t = A.eval t ^ 2 ∧
        Follows (referenceF b.g P (-1)) (t-r) (t+r) (U (t-r)) U ∧
        (∀ s ∈ Icc (t-r) (t+r), c*l*(1+|(s-t)/l|^(b.q+2)) ≤ Real.sqrt (U s)) ∧
        ∀ s : ℝ, |s-t| ≤ D*l →
          |P.eval s / Real.sqrt K - Real.sqrt (p i.castSucc)| < ε ∧
          |P.eval s * (P.derivative.eval s + b.g.eval s) -
            A.eval s * (A.derivative.eval s - b.g.eval s)| < ε*l ∧
          |U s / l^2 - (A.eval s/l)^2| < ε

/-- Hermite solvability, admissibility and the outward lower barrier (B.10).
The radius of the parameter ball can be arbitrarily small. -/
def ReferenceEstimates : Prop :=
  ∀ (L k : ℕ) (b : Model L k) M w, Setup b M w → ∀ χ : ℝ, 0 < χ →
    ∀ᶠ r in 𝓝[>] (0 : ℝ), let B := Metric.closedBall (central b χ) r
      Tracking b χ B ∧
      ∀ᶠ K : ℝ in atTop, ∀ p ∈ B, (∃! P, Jets b χ K p P) ∧
        ∀ P, Jets b χ K p P → PositiveLoop P ∧ P.natDegree ≤ max (L*m b+1) (M*L*m b)

end
end SmalePugh.Support.Growth.Negative
end

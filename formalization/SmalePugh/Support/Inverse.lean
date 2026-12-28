module

public import SmalePugh.Support.Moments

/-!
# Cubic coordinates, the genuine inverse germ and analytic division (§7.1)

The closed propositions are obligations for the proof stage. No proof is imported for them.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace SmalePugh.Support.Cubic
@[expose] public section

open Polynomial

def U : Polynomial ℝ := 1-X^2
def M : Polynomial ℝ := X*U
def L : Polynomial ℝ := (X^2+C (1/7))*U
def V : Polynomial ℝ := U-C (77/4)*L
def W : Polynomial ℝ := U*(11*X^2-4*X+1)
def Qstar : Polynomial ℝ := M+C (1/7)*V

/-- P is the primitive of the quadratic term minus its mean. -/
def fromPQ (P Q : Polynomial ℝ) (a b : ℝ) : Pair := (Q.derivative+C a,P.derivative+C b)

def mean (f : Polynomial ℝ) : ℝ := (∫ t in (-1 : ℝ)..1, f.eval t)/2

/-- The nine entries are m,n,ℓ,w,g,h,α,a,b with m²+n² = 1. -/
abbrev Chart := Fin 9 → ℝ

def Chart.valid (x : Chart) : Prop := x 0 ^ 2 + x 1 ^ 2 = 1 ∧ 0 ≤ x 2
def Chart.R (x : Chart) := C (x 2)*M + C (x 3)*V
def Chart.P (x : Chart) := C (x 0)*x.R + C (x 4)*L - C (x 1*x 6)*U
def Chart.Q (x : Chart) := C (x 1)*x.R + C (x 5)*L + C (x 0*x 6)*U
def Chart.beta (x : Chart) := x 0*x 5-x 1*x 4
def Chart.data (x : Chart) := fromPQ x.P x.Q (x 7) (x 8)
def Chart.delta (x : Chart) := max (max |x 8| |x 7|) (max (x 2 * |x 6|) (x 2 * |x.beta|))

def Chart.extreme (x : Chart) : Prop :=
  x 0 = 0 ∧ x 4 = 0 ∧ x 5 = 0 ∧ x 2 ^ 2 = 49*x 3 ^ 2 ∧ 0 < x 2

/-- Coordinates for the coefficient topology. -/
def vec (p : Pair) : Cubics := (fun i => p.1.coeff i.val, fun i => p.2.coeff i.val)

def ChartCoverage : Prop :=
  (∀ u : Cubics, vec (pair u) = u) ∧
  (∀ p : Pair, DegreeLE p 3 ↔ pair (vec p) = p) ∧
  (∀ p : Pair, DegreeLE p 3 ↔ ∃ x : Chart, x.valid ∧ x.data = p) ∧
  (∀ x : Chart, mean x.data.1 = x 7 ∧ mean x.data.2 = x 8 ∧
    Moments.ends (-1) x.P ∧ Moments.ends (-1) x.Q) ∧
  (∀ K : ℝ, ∃ B : ℝ, ∀ x : Chart, x.valid → ‖vec x.data‖ ≤ K → ‖x‖ ≤ B) ∧
  pair base = fromPQ 0 Qstar 0 0 ∧ W = -4*Qstar ∧ Center (pair base) (-1)

/-- Initial value at −1 of the trajectory passing through z at time t. -/
def backward (p : Pair) (t : ℝ) (z : ℂ) : Set (ℝ → ℂ) := {x | Solves p t (-1) z x}

def J (p : Pair) (t : ℝ) (z : ℂ) : ℂ :=
  open Classical in if h : (backward p t z).Nonempty then h.choose (-1) else 0

def I (p : Pair) (z : ℂ) : ℂ := if z = 0 then -2 * (mean p.2 : ℂ) else (J p 1 z-z)/z^2

def unit (p : Pair) (z : ℂ) : ℂ := if z = 0 then 1 else z / ret p (-1) z

/-- Inverse transport recurrence, integrated from −1 before taking any endpoints. -/
def jet (p : Pair) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, _ => 1
  | j+2, t => ∫ s in (-1 : ℝ)..t,
    -((j:ℝ)+1)*p.2.eval s*jet p (j+1) s - j*p.1.eval s*jet p j s

def tay (f : ℂ → ℂ) (z : ℂ) (j : ℕ) : ℂ := iteratedDeriv j f z / j.factorial

/-- The inverse is an analytic germ obtained by solving backwards. -/
def InverseLaw : Prop :=
  ∀ K : ℝ, ∃ ρ : ℝ, 0 < ρ ∧ ∀ p : Pair, DegreeLE p 3 → ‖vec p‖ ≤ K →
    Extension p ρ ∧
    (∀ t ∈ Icc (-1 : ℝ) 1, AnalyticOnNhd ℂ (J p t) (disc ρ) ∧
      (∀ z ∈ disc ρ, (backward p t z).Nonempty ∧ ∀ x ∈ backward p t z, x (-1) = J p t z) ∧
      ∀ j, tay (J p t) 0 j = (jet p j t : ℂ)) ∧
    AnalyticOnNhd ℂ (I p) (disc ρ) ∧ AnalyticOnNhd ℂ (unit p) (disc ρ) ∧
    (∀ j, tay (I p) 0 j = (jet p (j+2) 1 : ℂ)) ∧
    ∀ z ∈ disc ρ, let T := ret p (-1) z
      (backward p 1 T).Nonempty ∧ J p 1 T = z ∧ unit p z ≠ 0 ∧
      I p T = -(unit p z)^2 * DC p z ∧
      (I p z = 0 ↔ DC p z = 0) ∧ analyticOrderAt (I p) z = analyticOrderAt (DC p) z

/-- Vary ℓ,α,β at zero means, keeping mg+nh fixed. -/
def slice (x : Chart) (l α β : ℝ) : Chart :=
  let d := x 0*x 4+x 1*x 5
  ![x 0,x 1,l,x 3,x 0*d-x 1*β,x 1*d+x 0*β,α,0,0]

/-- Analytic division with the derivative at zero, never a raw 0/0. -/
def divide (f : ℝ → ℂ) (s : ℝ) : ℂ :=
  if s = 0 then deriv f 0 else f s / (s : ℂ)

def afterLength (x : Chart) (α β : ℝ) (z : ℂ) : ℂ :=
  divide (fun l => I (slice x l α β).data z) (x 2)

def I₁ (x : Chart) (z : ℂ) : ℂ :=
  divide (fun α => afterLength x α x.beta z - afterLength x 0 x.beta z) (x 6)

def I₂ (x : Chart) (z : ℂ) : ℂ := divide (fun β => afterLength x 0 β z) x.beta

/-- Local analytic separation of both means and of ℓα and ℓβ, including at
their simultaneous vanishing. -/
def Division : Prop :=
  ∀ x : Chart, x.valid → ∃ (r : ℝ) (A B : Chart → ℂ → ℂ), 0 < r ∧
    (∀ f ∈ ({I₁,I₂,A,B} : Set (Chart → ℂ → ℂ)),
      AnalyticOnNhd ℝ (Function.uncurry f) (Metric.ball x r ×ˢ disc r) ∧
      ∀ y ∈ Metric.ball x r, AnalyticOnNhd ℂ (f y) (disc r)) ∧
    ∀ y ∈ Metric.ball x r, y.valid → ∀ z ∈ disc r,
      I y.data z = y 8 * B y z + y 7 * A y z +
        y 2 * (y 6 * I₁ y z + y.beta * I₂ y z)

/-- The coefficient after both analytic divisions. -/
def K (x : Chart) (j : ℕ) : ℂ := tay (I₂ x) 0 (j-2)

end
end SmalePugh.Support.Cubic
end

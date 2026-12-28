module

public import SmalePugh.Support.Joint
public import SmalePugh.Support.Fixed

/-!
# Sharp fixed directions on the entire real domain (Corollary 10.3)

The closed propositions are obligations for the proof stage. No proof is imported for them.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace SmalePugh.Support.Cubic
@[expose] public section

open Polynomial Kernels

def bBound (g : Polynomial ℝ) : ℕ :=
  open Classical in
  if Line L.derivative g then 7 else if InPlane g then 5 else if mean g = 0 then 3 else 4

def Attained (g : Polynomial ℝ) (n : ℕ) : Prop :=
  ∀ V ∈ 𝓝 base, ∃ u ∈ V, let p := pair u
    ¬ Center p (-1) ∧ Line g p.2 ∧ nonzeroMass p = ↑n ∧
    ∀ r ∈ realZeros p, r ≠ 0 → Hyperbolic p (-1) r

/-- One neighborhood for the individual bound and fixed A, possibly a
smaller one for each fixed B line. Only nonzero real zeros are counted. -/
def GlobalFixed : Prop :=
  (∃ V : Set Cubics, IsOpen V ∧ base ∈ V ∧ ∀ u ∈ V, let p := pair u
    ¬ Center p (-1) →
      (∀ z ∈ realZeros p, z ≠ 0 → analyticOrderAt (D p) z ≤ 7) ∧
      (Line Qstar.derivative p.1 → nonzeroMass p ≤ 6)) ∧
  (∀ g, Direction g → ∃ V : Set Cubics, IsOpen V ∧ base ∈ V ∧
    ∀ u ∈ V, let p := pair u
      ¬ Center p (-1) → Line g p.2 →
        nonzeroMass p ≤ bBound g ∧ (mean g = 0 → D p 0 = 0)) ∧
  (∀ V ∈ 𝓝 base,
    (∃ u ∈ V, let p := pair u
      ¬ Center p (-1) ∧ ∃ z ∈ realZeros p, z ≠ 0 ∧ analyticOrderAt (D p) z = 7) ∧
    (∃ u ∈ V, let p := pair u
      ¬ Center p (-1) ∧ Line Qstar.derivative p.1 ∧ nonzeroMass p = 6)) ∧
  (∀ g, Direction g → Line L.derivative g → Attained g 7) ∧
  (∀ g, Direction g → InPlane g → ¬ Line L.derivative g → Attained g 5) ∧
  (∃ g, Direction g ∧ ¬ InPlane g ∧ mean g = 0 ∧ Attained g 3) ∧
  (∃ g, Direction g ∧ mean g ≠ 0 ∧ Attained g 4)

/-- Outside the two-dimensional span, the pure L' limit is impossible. -/
def OutsidePlane : Prop :=
  ∀ g, Direction g → ¬ InPlane g → ∀ x α v, Boundary.Approach x α v →
    (∀ n, Line g (x n).pair.2) → α ≠ 0 ∨ v 0 ≠ 0 ∨ v 1 ≠ 0

def fixedG (l : ℝ) := Qstar.derivative+C l*L.derivative

def fiveTarget (l η : ℝ) : Polynomial ℝ :=
  if l = 0 then
    X^4*(fixedLeading+C (8/5)) -
      C (8/5)*(X+C (11*η/6))*(X-C η)*(X-C (2*η))*(X-C (3*η))
  else X^7-2*X^3+C (1/2)*X+C η*(X^2+1)

/-- For l = 0 the change in w starts at order ten. For l ≠ 0 the exponent
of δ in u is five. All entries below are actual coordinates from (9.2). -/
def fiveChart (l δ : ℝ) (v : Weights) : Adapt :=
  let h := δ^4*v 2/N 1
  let u := if l = 0 then -δ else δ^5*v 3/l
  let w := if l = 0 then 1/7+δ^10*v 3*v 4 else 1/7-l*δ^6*v 4
  let b := u*(1/7-w)
  let γ := u*(l-h)-77*b/4
  ![1,w,h,u,γ,b,γ*δ^7*v 5,0]

def FiveRoots : Prop :=
  ∀ l : ℝ, ∀ᶠ η in 𝓝[>] (0 : ℝ), let f := fiveTarget l η
    {z : ℝ | f.eval z = 0}.encard = 5 ∧
    (∀ z : ℝ, f.eval z = 0 → z ≠ 0 ∧ f.derivative.eval z ≠ 0) ∧
    ∃ v : Weights, v 0 = (if l = 0 then -1 else 0) ∧ v 1 = 0 ∧ v 3 ≠ 0 ∧
      (l = 0 → v 3 = v 2/N 1) ∧ v 6 = 0 ∧ monic 1 1 v = X*f ∧
      Tendsto (fun δ => fiveChart l δ v) (𝓝[>] (0 : ℝ)) (𝓝 origin) ∧
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), let x := fiveChart l δ v
        let p := x.pair
        p.2 = C (x 3)*fixedG l ∧ D p 0 = 0 ∧ analyticOrderAt (D p) 0 = 1 ∧
        nonzeroMass p = 5 ∧ ∀ z ∈ realZeros p, z ≠ 0 → Hyperbolic p (-1) z

/-- Outside S with zero mean, two outer roots and one small nonzero root.
For nonzero mean the two outer pairs give four. -/
def OtherDirections : Prop :=
  (∃ ζ : ℝ, let g := U.derivative+C ζ*L.derivative
    ¬ InPlane g ∧ mean g = 0 ∧ F g 1 = 0 ∧ deriv (F g) 1 ≠ 0 ∧
    ∀ δ : ℝ, 0 < δ → ∀ᶠ ε in 𝓝[>] (0 : ℝ), let p := (Qstar.derivative+C (ε^2),C ε*g)
      D p 0 = 0 ∧ deriv (D p) 0 = 2*ε^2 ∧ nonzeroMass p = 3 ∧
      (∃ z ∈ realZeros p, z ≠ 0 ∧ |z| < δ ∧ Hyperbolic p (-1) z) ∧
      ∀ σ ∈ signs, ∃ z ∈ realZeros p, |z-σ*Real.sqrt 2| < δ ∧ Hyperbolic p (-1) z) ∧
  ∃ v : Three, v 0 = 1 ∧ mean (numer v) = 1 ∧ Attained (numer v) 4

end
end SmalePugh.Support.Cubic
end

module

public import SmalePugh.Support.Weighted
public import SmalePugh.Support.Wronskians

/-!
# Analytic shooting at infinite initial amplitude (§10.2, step 1)

The closed propositions are obligations for the proof stage. No proof is imported for them.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace SmalePugh.Support.Cubic.Boundary
@[expose] public section

open Kernels

/-- y = √2/|r|. Only y > 0 represents an actual finite initial value. -/
def initial (σ y : ℝ) := σ * Real.sqrt 2 / y
def endpoint (left : Bool) : ℝ := if left then -1 else 1

def yField (p : Pair) (σ t y : ℝ) : ℝ :=
  -2*p.1.eval t/y - Real.sqrt 2*σ*p.2.eval t

def clockField (p : Pair) (σ y t : ℝ) : ℝ :=
  -y / (2*p.1.eval t + Real.sqrt 2*σ*p.2.eval t*y)

abbrev Shoots := Cubics → ℝ → Bool → ℝ → ℝ

/-- For positive y these are genuine half solutions all the way to the cut. -/
def Shot (p : Pair) (σ : ℝ) (left : Bool) (y z : ℝ) : Prop :=
  ∃ Y, Follows (yField p σ) (endpoint left) 0 y Y ∧ Y 0 = z ∧
    ∀ t ∈ uIcc (endpoint left) 0, 0 < Y t

/-- Near y = 0 first integrate t as a function of Y up to the small section e.
The denominator is separated from zero even at the starting end. -/
def InverseSection (S : Shoots) (V : Set Cubics) (σ : ℝ) (left : Bool) : Prop :=
  ∃ (e : ℝ) (L : Cubics → ℝ → ℝ), 0 < e ∧
    AnalyticOnNhd ℝ (Function.uncurry L) (V ×ˢ Ioo (-e/2) (e/2)) ∧
    ∀ v ∈ V, deriv (L v) 0 = 0 ∧ ∀ y ∈ Ioo (-e/2) (e/2),
      (∃ t, Follows (clockField (pair v) σ) y e (endpoint left) t ∧ t e = L v y ∧
        ∀ u ∈ Icc y e,
          2*(pair v).1.eval (t u) + Real.sqrt 2*σ*(pair v).2.eval (t u)*u ≠ 0) ∧
      ∃ Y, Follows (yField (pair v) σ) (L v y) 0 e Y ∧ Y 0 = S v σ left y ∧
        ∀ t ∈ uIcc (L v y) 0, 0 < Y t

def difference (S : Shoots) (v : Cubics) (σ y : ℝ) : ℝ :=
  (S v σ false y ^ 2 - S v σ true y ^ 2)/4

def removeY (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  if y = 0 then iteratedDeriv 2 f 0 else deriv f y / y

def Shooting (T : ℝ) (V : Set Cubics) (S : Shoots) : Prop :=
  IsOpen V ∧ base ∈ V ∧ ∀ σ ∈ signs,
    (∀ left, InverseSection S V σ left ∧
      AnalyticOnNhd ℝ (fun p : Cubics × ℝ => S p.1 σ left p.2) (V ×ˢ Icc 0 T) ∧
      ∀ v ∈ V, deriv (S v σ left) 0 = 0 ∧ ∀ y ∈ Ioc (0 : ℝ) T,
        Shot (pair v) σ left y (S v σ left y) ∧ 0 < deriv (S v σ left) y) ∧
    AnalyticOnNhd ℝ (fun p : Cubics × ℝ => removeY (difference S p.1 σ) p.2) (V ×ˢ Icc 0 T) ∧
    ∀ v ∈ V, deriv (difference S v σ) 0 = 0 ∧
      ∀ y ∈ Ioc (0 : ℝ) T, let r := initial σ y
        (difference S v σ y = 0 ↔ r ∈ realZeros (pair v)) ∧
        (r ∈ realZeros (pair v) →
          analyticOrderAt (difference S v σ) y = analyticOrderAt (D (pair v)) r)

/-- Count both signs through y < T. The circle |r| = √2/T belongs to the inner part. -/
def BoundaryCharts : Prop :=
  ∀ T : ℝ, 0 < T → ∃ V S, Shooting T V S ∧ ∀ v ∈ V, let p := pair v
    mass p = zeros (D p) {r ∈ realDomain p | |r| ≤ Real.sqrt 2/T} +
      zeros (difference S v 1) (Ioo 0 T) + zeros (difference S v (-1)) (Ioo 0 T)

/-- At the specified center, the four small coordinates are a,b,v,γ.
No condition fixes either polynomial. -/
def delta (x : Adapt) := max (max |x 6| |x 7|) (max |x 5| |x 4|)

def Approach (x : ℕ → Adapt) (α : ℝ) (v : Three) : Prop :=
  Tendsto x atTop (𝓝 origin) ∧ max |α| ‖v‖ = 1 ∧
    (∀ n, ¬ Center (x n).pair (-1) ∧ 0 < delta (x n)) ∧
    Tendsto (fun n => x n 6 / delta (x n)) atTop (𝓝 α) ∧
    Tendsto (fun n => (![x n 7,x n 5,x n 4] : Three) / (fun _ => delta (x n))) atTop (𝓝 v)

def ExtractDirection : Prop :=
  ∀ p : ℕ → Cubics, Tendsto p atTop (𝓝 base) → (∀ n, ¬ Center (pair (p n)) (-1)) →
    ∃ (l : ℕ → ℕ) (x : ℕ → Adapt) (α : ℝ) (v : Three),
      StrictMono l ∧ Approach x α v ∧ ∀ n, (x n).pair = pair (p (l n))

def inner (α : ℝ) (v : Three) (r : ℝ) : ℝ :=
  2*α*r + ∫ t in (-1 : ℝ)..1, (numer v).eval t * Real.sqrt (1+r^2*W.eval t/2)

def order (α : ℝ) (v : Three) : ℕ :=
  if v 0 ≠ 0 then 0 else if α ≠ 0 then 1 else if v 1 ≠ 0 then 2 else 8

/-- The limiting analytic function in the initial variable, near zero. -/
def InnerLimit : Prop :=
  ∀ x α v, Approach x α v → ∃ (ρ : ℝ) (f : ℂ → ℂ),
    LimitOn ρ (fun n z => DC (x n).pair z / delta (x n)) f ∧
    (∀ r : ℝ, |r| ≤ ρ → f r = (inner α v r : ℂ)) ∧
    analyticOrderAt f 0 = ↑(order α v) ∧
    ∀ᶠ T : ℝ in atTop, ∀ᶠ n in atTop, let p := (x n).pair
      Extension p (Real.sqrt 2/T) ∧ zeros (DC p) (disc (Real.sqrt 2/T)) = ↑(order α v)

/-- Analytic convergence means uniform convergence of holomorphic extensions
on a small closed disc around each real point of the interval. -/
def LocalLimit (T : ℝ) (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ) : Prop :=
  ∀ y ∈ Icc (0 : ℝ) T, ∃ (ρ : ℝ) (F : ℕ → ℂ → ℂ) (G : ℂ → ℂ), LimitOn ρ F G ∧
    (∀ t : ℝ, |t| ≤ ρ → G t = (g (y+t) : ℂ)) ∧
    ∀ᶠ n in atTop, ∀ t : ℝ, |t| ≤ ρ → F n t = (f n (y+t) : ℂ)

def M (S : Shoots) (x : ℕ → Adapt) (σ : ℝ) (n : ℕ) := difference S (vec (x n).pair) σ

/-- Both limiting equations (10.4), including the divided derivative at y = 0.
Use the analytic extension of F from the right in the first equation. -/
def OuterLimit : Prop :=
  ∀ x α v, Approach x α v → ∀ T : ℝ, 0 < T → ∀ V S, Shooting T V S →
  ∀ K, Continues basis K → ∀ σ ∈ signs,
    LocalLimit T (fun n y => M S x σ n y / delta (x n))
      (fun y => 2*α+σ/Real.sqrt 2 * Hprimitive K v y) ∧
    LocalLimit T (fun n y => removeY (M S x σ n) y / delta (x n))
      (fun y => σ/Real.sqrt 2 * H K v y)

end
end SmalePugh.Support.Cubic.Boundary
end

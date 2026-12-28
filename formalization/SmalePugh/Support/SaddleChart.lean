module

public import SmalePugh.Support.Transit

/-!
# Invariant curves and the estimate through saddle ratio one (§5.2)

The closed propositions are obligations for the proof stage. No proof is imported for them.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace SmalePugh.Support.Saddles
@[expose] public section

open Polynomial

variable {m : ℕ}

def line (p : Pair) (σ t s v : ℝ) : ℝ :=
  -v - σ*p.2.eval (t+s) - p.1.eval (t+s)/(s*v)

/-- Both analytic slope branches at the saddle. The equation is imposed off the
singular point, with the characteristic equation at the point itself. -/
def Slopes : Prop :=
  ∀ (m d : ℕ) (h : Pattern m), Proper h → 2*m-1 ≤ d → ∀ σ ∈ signs, ∀ i : Fin m,
    let t := h.t i
    ∃ r : ℝ, 0 < r ∧ ∀ τ ∈ signs, ∃ v : Coeff d × ℝ → ℝ,
      ∀ p, nearby h d r p → let f := fun s => v (coords d p,s)
        f 0 ^ 2 + σ*p.2.eval t*f 0 + p.1.derivative.eval t = 0 ∧
        -1 + p.1.derivative.eval t / f 0 ^ 2 < 0 ∧
        ∀ s : ℝ, |s| < r → AnalyticAt ℝ v (coords d p,s) ∧ 0 < τ*f s ∧
          (s ≠ 0 → s * deriv f s = line p σ t s (f s))

abbrev Plane := ℝ × ℝ
def box : Set Plane := Icc (0,0) (1,2)
def straight (p : ℝ) (a : Plane → ℝ) (z : Plane) : Plane :=
  (z.1,z.2*(-p+z.1*z.2*a z))

/-- Coordinates run from the straightened sector (X,Y) to physical (t,u).
The transformed correction vanishes on both axes. Time rescaling is positive. -/
def Chart (p : Pair) (σ t : ℝ) (φ : Plane → Plane) (speed a : Plane → ℝ) : Prop :=
  φ 0 = (t,0) ∧ InjOn φ box ∧
  (∀ x ∈ Ioc (0 : ℝ) 1, t < (φ (x,0)).1) ∧
  (∀ y ∈ Ioc (0 : ℝ) 2, (φ (0,y)).1 < t) ∧
  ∀ z ∈ box, (z ≠ 0 → 0 < (φ z).2) ∧ 0 < speed z ∧
    (∃ L : Plane ≃L[ℝ] Plane, HasFDerivAt φ L.toContinuousLinearMap z) ∧
    fderiv ℝ φ z (straight (ratio p σ t) a z) = speed z • sector p σ (φ z)

/-- Common sections and analytic parameter dependence in a fixed degree chart. -/
def Straightening : Prop :=
  ∀ (m d : ℕ) (h : Pattern m), Proper h → 2*m-1 ≤ d → ∀ σ ∈ signs, ∀ i : Fin m,
    ∃ (r : ℝ) (φ : Coeff d × Plane → Plane) (v a : Coeff d × Plane → ℝ),
      0 < r ∧ ∀ p, nearby h d r p → let x := coords d p
        |ratio p σ (h.t i)-1| < 1/4 ∧
        Chart p σ (h.t i) (fun z => φ (x,z)) (fun z => v (x,z)) (fun z => a (x,z)) ∧
        ∀ z ∈ box, AnalyticAt ℝ φ (x,z) ∧ AnalyticAt ℝ v (x,z) ∧ AnalyticAt ℝ a (x,z)

/-- With T = −log X at entry and Y = exp(−ps) V, the exit Y is
exp(−pT) V(T). The witness is a solution over the entire transit time. -/
def LocalOutput (p : ℝ) (a : Plane → ℝ) (T L : ℝ) : Prop :=
  ∃ V, Follows (fun s u => let z := (Real.exp (s-T), Real.exp (-p*s)*u)
      u*z.1*z.2*a z) 0 T 1 V ∧ V T = L ∧
    (∀ s ∈ Icc (0 : ℝ) T, 0 < V s ∧ V s < 2) ∧
    Follows (fun _ => straight p a) 0 T (Real.exp (-T),1)
      (fun s => (Real.exp (s-T), Real.exp (-p*s)*V s))

/-- The same estimate controls the T derivative. It is uniform for a compact
parameter set and all ratios from 3/4 through 5/4. -/
def UniformLocal : Prop :=
  ∀ (d : ℕ) (K : Set (Coeff d)) (a : Coeff d × Plane → ℝ),
    IsCompact K → AnalyticOnNhd ℝ a (K ×ˢ box) →
    ∃ (C T₀ : ℝ), 0 < C ∧ 0 < T₀ ∧ ∀ x ∈ K, ∀ p ∈ Icc (3/4 : ℝ) (5/4),
      ∃ L : ℝ → ℝ, ∀ T : ℝ, T₀ < T →
        LocalOutput p (fun z => a (x,z)) T (L T) ∧ AnalyticAt ℝ L T ∧
        |L T - 1| + |deriv L T| ≤ C * Real.exp (-T/2)

end
end SmalePugh.Support.Saddles
end

module

public import SmalePugh.Support.Core

/-!
# Joint analytic continuation of finite trajectories and entire planar orbits (§§1–2)

The closed propositions are obligations for the proof stage. No proof is imported for them.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace SmalePugh.Support.Flow
@[expose] public section

/-- Extension in time is stated for a representative that agrees on the whole
original interval. No regularity is demanded of arbitrary exterior values. -/
def AbelTubes : Prop :=
  ∀ (𝕂 : Type) [RCLike 𝕂] (d : ℕ) (p : Coeff d) (a b : ℝ) (r : 𝕂) (x : ℝ → 𝕂),
    Solves (dataPair p) a b r x →
    ∃ (V : Set (Coeff d × 𝕂)) (J : Set ℝ) (X : Coeff d × 𝕂 → ℝ → 𝕂),
      IsOpen V ∧ (p,r) ∈ V ∧ IsOpen J ∧ OrdConnected J ∧ uIcc a b ⊆ J ∧
      AnalyticOnNhd ℝ (Function.uncurry X) (V ×ˢ J) ∧ EqOn (X (p,r)) x (uIcc a b) ∧
      ∀ v ∈ V, X v a = v.2 ∧ ∀ t ∈ J,
        HasDerivAt (X v) (velocity (dataPair v.1) t (X v t)) t ∧
        AnalyticAt 𝕂 (fun u => X (v.1,u) t) v.2

abbrev Plane := ℝ × ℝ

/-- A neighborhood for a given finite trajectory of an autonomous field,
with matching at the starting point and uniqueness throughout the segment. -/
def PlanarTubes : Prop :=
  ∀ (f g : BiPoly) (a b : ℝ) (u : Plane) (x : ℝ → Plane),
    Follows (fun _ => field f g) a b u x →
    ∃ (V : Set Plane) (J : Set ℝ) (X : Plane → ℝ → Plane),
      IsOpen V ∧ u ∈ V ∧ IsOpen J ∧ OrdConnected J ∧ uIcc a b ⊆ J ∧
      AnalyticOnNhd ℝ (Function.uncurry X) (V ×ˢ J) ∧ EqOn (X u) x (uIcc a b) ∧
      ∀ v ∈ V, X v a = v ∧ (∀ t ∈ J, HasDerivAt (X v) (field f g (X v t)) t) ∧
        ∀ y, Follows (fun _ => field f g) a b v y → EqOn (X v) y (uIcc a b)

/-- Nonconstant entire periodic trajectories are regular simple closed curves
when restricted to a single least period. -/
def PeriodicImages : Prop :=
  ∀ (f g : BiPoly) (z : ℝ → Plane), (∀ t, HasDerivAt z (field f g (z t)) t) →
    (∃ T : ℝ, 0 < T ∧ Function.Periodic z T) → (∃ s t, z s ≠ z t) →
    AnalyticOnNhd ℝ z univ ∧ (∀ t, field f g (z t) ≠ 0) ∧ IsCompact (range z) ∧
    ∃ τ : ℝ, 0 < τ ∧ Function.Periodic z τ ∧
      (∀ T : ℝ, 0 < T → Function.Periodic z T → τ ≤ T) ∧
      ∀ a : ℝ, InjOn z (Ico a (a+τ)) ∧ z '' (Ico a (a+τ)) = range z

/-- The multiplier may vary along the leg, but must keep one strict sign there.
In particular the clearing factor need not be positive on the whole plane. -/
def ChangeClock : Prop :=
  ∀ (f g : BiPoly) (σ T : ℝ) (w : Plane → ℝ) (x : ℝ → Plane),
    σ ∈ signs → 0 < T → Follows (fun _ u => w u • field f g u) 0 T (x 0) x →
    ContinuousOn (w ∘ x) (Icc 0 T) → (∀ t ∈ Icc 0 T, 0 < σ*w (x t)) →
    ∃ (S : ℝ) (φ : ℝ → ℝ) (z : ℝ → Plane),
      0 < S ∧ StrictMonoOn φ (Icc 0 T) ∧ φ '' (Icc 0 T) = Icc 0 S ∧
      φ 0 = 0 ∧ φ T = S ∧ Follows (fun _ u => σ • field f g u) 0 S (x 0) z ∧
      ∀ t ∈ Icc 0 T, z (φ t) = x t ∧ HasDerivWithinAt φ (σ*w (x t)) (Icc 0 T) t

end
end SmalePugh.Support.Flow
end

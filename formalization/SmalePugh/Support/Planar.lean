module

public import SmalePugh.Support.Core

/-!
# Finite selections, return brackets and geometric orbits (§2.1, §2.4)

The closed propositions are obligations for the proof stage. No proof is imported for them.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace SmalePugh.Support.Planar
@[expose] public section

/-- Endpoint obtained in an open space-time tube. -/
def EndAt (F : ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ)) (r s : ℝ) : Prop :=
  ∃ x, Follows F 0 1 r x ∧ x 1 = s ∧ ∀ t ∈ Icc (0 : ℝ) 1, (t, x t) ∈ U

/-- An isolated graph, detected by its initial coordinate. -/
def IsolatedAt (F : ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ)) (r : ℝ) : Prop :=
  EndAt F U r r ∧ ∃ η : ℝ, 0 < η ∧ ∀ s : ℝ, |s - r| < η → EndAt F U s s → s = r

/-- A scalar time-one map on a bracket with all paths in the indicated tube. -/
def ScalarBracket (F : ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ)) (I : ℝ × ℝ) (T : ℝ → ℝ) : Prop :=
  Bracket (fun r => T r - r) I ∧ ∀ r ∈ Icc I.1 I.2, EndAt F U r (T r)

/-- Lemma 2.1. A single small shift for the entire selection. Only the total is preserved. -/
def SimultaneousCrossings : Prop :=
  ∀ (F : ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ)), IsOpen U →
    AnalyticOnNhd ℝ (Function.uncurry F) U →
    ∀ (N : ℕ) (r : Fin N → ℝ), Function.Injective r → (∀ i, IsolatedAt F U (r i)) →
    ∀ V : Set ℝ, IsOpen V → range r ⊆ V → ∀ ε : ℝ, 0 < ε →
    ∃ δ : ℝ, 0 < |δ| ∧ |δ| < ε ∧ ∃ I : Fin N → ℝ × ℝ, Separated I ∧
      ∀ i, Icc (I i).1 (I i).2 ⊆ V ∧
        ∃ T, ScalarBracket (fun t h => F t h + δ) U (I i) T

/-- Reciprocal equation with the pole excluded by the graph condition. -/
def reciprocal (p : Pair) (t v : ℝ) : ℝ := -p.2.eval t - p.1.eval t / v

/-- The mean of the quadratic coefficient on [0,1]. -/
def meanB (p : Pair) : ℝ := ∫ t in (0 : ℝ)..1, p.2.eval t

/-- Both signs use all nonzero isolated points. The second comparison uses only positives. -/
def Selection {N : ℕ} (p : Pair) (pos : Bool) (r : Fin N → ℝ) : Prop :=
  Function.Injective r ∧ ∀ i, r i ∈ isolated p 0 ∧ r i ≠ 0 ∧ (pos = true → 0 < r i)

/-- Reciprocal path correspondence on a full bracket, away from the pole. -/
def ReciprocalLaw : Prop :=
  ∀ (p : Pair) (r : ℝ), r ≠ 0 →
    (∀ x, Solves p 0 1 r x → (∀ t ∈ Icc (0 : ℝ) 1, 0 < r * x t) ∧
      Follows (reciprocal p) 0 1 r⁻¹ (fun t => (x t)⁻¹)) ∧
    (∀ v, Follows (reciprocal p) 0 1 r⁻¹ v →
      (∀ t ∈ Icc (0 : ℝ) 1, v t ≠ 0) → Solves p 0 1 r (fun t => (v t)⁻¹))

/-- Shift B while preserving degree bounds, and choose compact one-sign tubes. -/
def Prepare : Prop :=
  ∀ (p : Pair) (pos : Bool) (N : ℕ) (r : Fin N → ℝ), Selection p pos r →
    ∀ V : Set ℝ, IsOpen V → (∀ i, (r i)⁻¹ ∈ V) → ∀ ε : ℝ, 0 < ε →
    ∃ δ : ℝ, 0 < |δ| ∧ |δ| < ε ∧
      let q : Pair := (p.1, p.2 + Polynomial.C δ)
      meanB q ≠ 0 ∧ (∀ d, DegreeLE p d → DegreeLE q d) ∧
      ∃ I : Fin N → ℝ × ℝ, Separated I ∧ ∀ i, Icc (I i).1 (I i).2 ⊆ V ∧
        ∃ l u : ℝ, l < u ∧ (0 < l ∨ u < 0) ∧ (pos = true → 0 < l) ∧
          ∃ T, ScalarBracket (reciprocal q) (univ ×ˢ Ioo l u) (I i) T

/-- Total-degree bound on an actual two-component polynomial field. -/
def DegreeField (f g : BiPoly) (d : ℕ) : Prop := f.totalDegree ≤ d ∧ g.totalDegree ≤ d

/-- A common straight transverse section in an injective height coordinate. -/
def Vertical (sect : Set (ℝ × ℝ)) (H : ℝ × ℝ → ℝ) : Prop :=
  (∃ a : ℝ, ∃ J : Set ℝ, IsOpen J ∧ sect = {a} ×ˢ J) ∧
    InjOn H sect ∧ ContinuousOn H sect

/-- First positive flight in the chosen time orientation of the polynomial field. -/
def Flight (f g : BiPoly) (σ : ℝ) (sect : Set (ℝ × ℝ)) (u v : ℝ × ℝ) : Prop :=
  u ∈ sect ∧ v ∈ sect ∧ (field f g u).1 ≠ 0 ∧ (field f g v).1 ≠ 0 ∧
    ∃ τ : ℝ, 0 < τ ∧ ∃ z, Follows (fun _ x => σ • field f g x) 0 τ u z ∧
      z τ = v ∧ ∀ t ∈ Ioo 0 τ, z t ∉ sect

/-- Analytic increasing return in height on an interval. Orientation can vary by bracket. -/
def SectionMap (f g : BiPoly) (sect : Set (ℝ × ℝ)) (H : ℝ × ℝ → ℝ)
    (σ : ℝ) (K : Set ℝ) (T : ℝ → ℝ) : Prop :=
  Vertical sect H ∧ σ ∈ signs ∧ AnalyticOnNhd ℝ T K ∧
  ∀ h ∈ K, 0 < deriv T h ∧ ∃ u v, H u = h ∧ H v = T h ∧ Flight f g σ sect u v

/-- A common field and section with disjoint strict displacement brackets. -/
def Crossings {N : ℕ} (f g : BiPoly) (sect : Set (ℝ × ℝ)) (H : ℝ × ℝ → ℝ)
    (I : Fin N → ℝ × ℝ) : Prop :=
  Separated I ∧ ∀ i, ∃ σ T, SectionMap f g sect H σ (Icc (I i).1 (I i).2) T ∧
    Bracket (fun h => T h - h) (I i)

/-- One circuit per bracket gives distinct isolated whole periodic images. -/
def IsolateCircuits : Prop :=
  ∀ (N : ℕ) (f g : BiPoly) sect H (I : Fin N → ℝ × ℝ), Crossings f g sect H I →
    ∃ C : Fin N → Set (ℝ × ℝ), Function.Injective C ∧ ∀ i,
      LimitCycle f g (C i) ∧ ∃ u, C i ∩ sect = {u} ∧ H u ∈ Ioo (I i).1 (I i).2

/-- A geometric lower bound allowing the realizing field to depend on the finite selection. -/
def FieldWith (d N : ℕ) : Prop :=
  ∃ f g : BiPoly, DegreeField f g d ∧ ↑N ≤ {S | LimitCycle f g S}.encard

/-- Both lens lifts and the compressed lift, including the empty selection. -/
def FiniteLifts : Prop :=
  (∀ (r d N : ℕ) (p : Pair) (s : Fin N → ℝ), 2 ≤ r → DegreeLE p d →
    (d ≤ 2*r+1 → Selection p false s → FieldWith (r+3) (N+(r-1))) ∧
    (d ≤ 2*r-1 → Selection p true s → FieldWith (r+2) (N+(r-1)))) ∧
  (∀ (d N : ℕ) (p : Pair) (s : Fin N → ℝ), 1 ≤ d → DegreeLE p d →
    Selection p false s → FieldWith (compressionDegree d + 3) (N+2))

/-- Reassemble an extended cardinal from finite injections. At most one isolated point
is omitted by the reciprocal. The positive count omits no positive point. -/
def RecoverCounts : Prop :=
  ∀ p : Pair,
    count p 0 ≤ 1 + (⨆ n : ℕ, ⨆ (_ : ∃ s : Fin n → ℝ, Selection p false s), (n : ℕ∞)) ∧
    signed p 0 1 = ⨆ n : ℕ, ⨆ (_ : ∃ s : Fin n → ℝ, Selection p true s), (n : ℕ∞)

/-- A bounded nonempty family of extended natural numbers has a maximal finite member. -/
def Attainment : Prop :=
  ∀ (S : Set ℕ∞) (B : ℕ), S.Nonempty → (∀ n ∈ S, n ≤ B) →
    sSup S < ⊤ ∧ sSup S ∈ S

/-- Exact field-by-field reading of (P). The bound precedes the components. -/
def UniformityReading : Prop :=
  PlanarUniformity ↔ ∀ d : ℕ, 1 ≤ d → ∃ b : ℕ, ∀ f g : BiPoly,
    f.totalDegree ≤ d → g.totalDegree ≤ d → {S | LimitCycle f g S}.encard ≤ b

end
end SmalePugh.Support.Planar
end

module

public import SmalePugh.Support.Shooting
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Profile interpolation and the first simultaneous construction (§§3.2 and 3.4)

The closed propositions are obligations for the proof stage. No proof is imported for them.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace SmalePugh.Support.Growth
@[expose] public section

open Polynomial

/-- Slots are numbered in increasing time. Traversal order is a separate datum. -/
structure Slot where
  t : ℝ
  σ : ℝ
  left : Bool
  letter : Letter

abbrev Nodes (L : ℕ) := Fin L → Slot

def Assigned {L : ℕ} (first : Bool) (a : Layout) (w : Lists) (d : Nodes L) : Prop :=
  StrictMono (fun i => (d i).t) ∧
  (∀ i, (d i).σ ∈ signs ∧ (d i).t ∈ a.zone (d i).left) ∧
  ∀ σ ∈ signs, ∀ left : Bool, ∃ order : Fin (w σ left).length → Fin L,
    (∀ i, (d i).σ = σ ∧ (d i).left = left ↔ i ∈ range order) ∧
    (∀ j, (d (order j)).letter = (w σ left).get j) ∧
    StrictMono (fun j => orient first a σ left * (d (order j)).t)

def width (first : Bool) (g : Polynomial ℝ) (x : Slot) : ℝ :=
  x.letter.1 / ((if first then 1 else 2) * |g.eval x.t|)

/-- Direction is inside the polynomial argument, so it affects *all* odd jets. -/
def argument (first : Bool) (g : Polynomial ℝ) (a : Layout) (x : Slot) (l : ℝ) : Polynomial ℝ :=
  C (orient first a x.σ x.left / (width first g x * l)) * (X - C x.t)

def localQ (first : Bool) (g : Polynomial ℝ) (a : Layout) (x : Slot) (l : ℝ) : Polynomial ℝ :=
  x.letter.2.comp (argument first g a x l)

def two (w v : Word) : Lists :=
  fun σ left => if σ = 1 then (if left then w else v) else []

/-- The nonnegative polynomial (3.5) in the original time coordinate. -/
def blend {L : ℕ} (first : Bool) (g : Polynomial ℝ) (a : Layout)
    (d : Nodes L) (m : ℕ) (N : ℝ) : Polynomial ℝ :=
  ∑ i, C (((d i).t * (1-(d i).t))⁻¹) * X * (1-X) *
    (∏ j ∈ Finset.univ.erase i,
      (C (((d i).t-(d j).t)⁻¹) * (X-C (d j).t))^(m+2)) * localQ first g a (d i) N⁻¹

/-- The two-word blend uses the positive branch. For the second kernel the initial
scaling differs from Appendix B by a factor of two, hence the width correction. -/
def singleBlend {L : ℕ} (first : Bool) (g : Polynomial ℝ) (a : Layout)
    (d : Nodes L) (m : ℕ) (N : ℝ) : Polynomial ℝ :=
  blend first g a d m (if first then N else N/2)

/-- Lemma 3.2. One sequence for every compact positive input interval. -/
def TwoShots : Prop :=
  ∀ (g : Polynomial ℝ) (a : Layout) (first : Bool) (m : ℕ) (w v : Word),
    a.Fits g → Even m → Admissible m w → Admissible m v →
    let L := w.length + v.length
    1 ≤ L → ∃ d : Nodes L, Assigned first a (two w v) d ∧
      (∀ N : ℝ, 0 < N → let H := singleBlend first g a d m N
        H.natDegree ≤ L * (m+2) ∧ H.eval 0 = 0 ∧ H.eval 1 = 0 ∧
        ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ H.eval t) ∧
      ∀ K, PositiveInterval K → ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℝ in atTop,
        let H := singleBlend first g a d m N
        ∀ left : Bool, ∃ T, Shot (singlePair first g H N)
          (fun _ => singleF first g H N) (fun _ => singleX first H N) 1
          (start first a 1 left) (finish first a 1 left) K T ∧
          CloseC1 K ε T (run first (two w v 1 left))

/-- Agreement of the first b coefficients in the local Taylor coordinate. -/
def Jet (b : ℕ) (t : ℝ) (P Q : Polynomial ℝ) : Prop :=
  (X-C t)^b ∣ P-Q

def phi (b : ℕ) (v : ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..v, (1-s^2)^(b/2-1)) / (∫ s in (0 : ℝ)..1, (1-s^2)^(b/2-1))

def frequency (p : ℕ) : ℝ := Real.cos (Real.pi/(2*p))

/-- (3.10) pulled back from [−1,1] by t ↦ 2t−1. -/
def contact (p j : ℕ) : ℝ :=
  (1 + Real.cos (j * Real.pi / p) / frequency p) / 2

def Contact (p : ℕ) (σ t : ℝ) : Prop :=
  ∃ j : ℕ, 1 ≤ j ∧ j < p ∧ (-1 : ℝ)^j = -σ ∧ t = contact p j

def Flat (p b : ℕ) (S₀ : Polynomial ℝ) : Prop :=
  S₀.natDegree = p*(b-1) ∧ S₀.eval 0 = 0 ∧ S₀.eval 1 = 0 ∧
  ∀ t ∈ Icc (0 : ℝ) 1,
    S₀.eval t = phi b (Real.cos (p * Real.arccos (frequency p * (2*t-1)))) ∧
    |S₀.eval t| ≤ 1 ∧ ∀ σ ∈ signs, (1 + σ*S₀.eval t = 0 ↔ Contact p σ t) ∧
      (Contact p σ t → analyticOrderAt (fun x => 1 + σ*S₀.eval x) t = b)

def ContactJets {L : ℕ} (a : Layout) (g : Polynomial ℝ) (d : Nodes L)
    (p b q : ℕ) (N : ℝ) (J : Polynomial ℝ) : Prop :=
  J.natDegree ≤ b*(p-1)+1 ∧ J.eval 0 = 0 ∧ J.eval 1 = 0 ∧
  (∀ i, Jet b (d i).t (C (d i).σ * J) (localQ true g a (d i) N⁻¹)) ∧
  ∀ σ ∈ signs, ∀ t, Contact p σ t → (∀ i, (d i).t ≠ t) →
    Jet b t (C σ * J) (C (N^q))

def heights (N : ℝ) (r : ℕ) (S₀ J : Polynomial ℝ) (σ : ℝ) : Polynomial ℝ :=
  C (N^r) * (1+C σ*S₀) + C σ * J

/-- Contact spacing, exact jets and the common limit for A = g. The symmetric
field is transformed back to unit time before differentiating H₊. -/
def FirstConstruction : Prop :=
  ∀ (g : Polynomial ℝ) (a : Layout), a.Fits g → ∃ M : ℕ, 0 < M ∧
  ∀ (q : ℕ) (w : Lists), FourWords w q → let r := 2*q+2
    let b := r+2
    ∃ (p : ℕ) (S₀ : Polynomial ℝ) (d : Nodes (length4 w)),
      2 ≤ p ∧ p ≤ M*length4 w ∧ Flat p b S₀ ∧ Assigned true a w d ∧
      (∀ i, Contact p (d i).σ (d i).t) ∧
      (∀ N : ℝ, 0 < N → ∃! J, ContactJets a g d p b q N J) ∧
      ∀ K, PositiveInterval K → ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℝ in atTop,
        ∀ J, ContactJets a g d p b q N J →
          let H := heights N r S₀ J
          let P := singlePair true g (H 1) N
          P.2.natDegree ≤ b*p ∧ Realization true g P (pairedF g H N) (pairedX H N) ∧
          ∃ T, FourShots true a P (pairedF g H N) (pairedX H N) K T ∧ Approximates true K ε T w

end
end SmalePugh.Support.Growth
end

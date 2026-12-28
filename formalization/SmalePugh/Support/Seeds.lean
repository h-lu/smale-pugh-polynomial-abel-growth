module

public import SmalePugh.Support.Moments
public import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# The nine rational seeds and the separate contraction step (§4.4)

The closed propositions are obligations for the proof stage. No proof is imported for them.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace SmalePugh.Support.Moments
@[expose] public section

open Polynomial

/-- Columns of Table 1. The exponents u,v,w are signed. -/
structure Seed where
  d : ℕ
  i : ℕ
  j : ℕ
  steps : ℕ
  bits : ℕ
  radiusBits : ℕ
  u : ℤ
  v : ℤ
  w : ℤ
  z : List ℤ

/-- Haibo Lu, Table 1, extracted from the locked paper/seeds.tex.
Each seed is scaled by 2⁻¹⁶ before Newton iteration. -/
def table : List Seed := [
  ⟨4, 3, 0, 4, 165, 101, 6, -161, -5,
    [291, 43333, 11554, -46803, -10291]⟩,
  ⟨5, 0, 1, 5, 194, 122, 13, -186, -12,
    [26995, 62232, -7549, 32233, 50992, -24224, 34932]⟩,
  ⟨6, 0, 2, 5, 223, 143, 12, -206, -5,
    [30855, -25417, -19178, -43432, -3194, -31313, 27690, 61629, 6898]⟩,
  ⟨7, 1, 4, 5, 253, 165, 10, -239, -4,
    [47268, -8849, 34173, -30935, 27182, -26915, 41312, 42433, -23314, -24757, 37105]⟩,
  ⟨8, 7, 0, 6, 283, 187, 14, -269, -7,
    [3464, 3238, 40289, -10262, 58257, 54903, 36196, 13372, 23541, 17452, 2077, 7760, -1101]⟩,
  ⟨9, 4, 0, 6, 313, 209, 19, -300, -17,
    [18479, 8868, 38939, 28547, 2496, 14765, 12043, 15566, 63376, 28041, -8327, 10057, 7894, -7876, -4056]⟩,
  ⟨10, 0, 2, 6, 343, 231, 27, -323, -17,
    [-15539, 32190, -9637, 42382, -51656, 7570, -40707, -8252, -3358, 53607, -42284, 28814, -57230, 20768, -50424, 120, -25631]⟩,
  ⟨11, 5, 1, 6, 373, 253, 15, -345, 0,
    [-19209, -26962, -27961, 6377, -55398, -25566, 61293, 7025, 60560, -51242, 17254, -5200, -49151, 15161, 27257, -34400, -7960, -12202, 9089]⟩,
  ⟨12, 3, 0, 7, 404, 276, 18, -380, -10,
    [-8555, 47060, -31685, 6301, 47837, -8264, 28830, -2994, 3868, 10371, 32551, 8256, 16327, 2337, 6049, 10023, 3994, 5665, -10084, 542, -170]⟩
]

def dim (s : Seed) : ℕ := 2*s.d-3
def Acceptable (s : Seed) : Prop :=
  4 ≤ s.d ∧ s.d ≤ 12 ∧ s.i < s.d ∧ s.j < s.d ∧ s.i ≠ s.j ∧ s.z.length = dim s

def basis (i : ℕ) : Polynomial ℝ :=
  Chebyshev.T ℝ ((i : ℤ)+2) - Chebyshev.T ℝ i

def coord {l : ℕ} (x : Vec l) (i : ℕ) : ℝ := if h : i < l then x ⟨i,h⟩ else 0

/-- Delete aᵢ, bᵢ, bⱼ. All other entries stay in ascending order. -/
def seedPair (s : Seed) (x : Vec (dim s)) (β : ℝ) : Pair :=
  let a := fun i : ℕ => if i = s.i then 1 else coord x (i - if s.i < i then 1 else 0)
  let b := fun i : ℕ => if i = s.i then 0 else if i = s.j then 1 else
    coord x (s.d-1+i-(if s.i < i then 1 else 0)-(if s.j < i then 1 else 0))
  (∑ i ∈ Finset.range s.d, C (a i)*basis i,
    (∑ i ∈ Finset.range s.d, C (b i)*basis i).derivative + C β)

def equations (s : Seed) (x : Vec (dim s)) : Vec (dim s) :=
  fun i => moment (-1) (seedPair s x 0) (i.val+1)

def lastMoment (s : Seed) (x : Vec (dim s)) : ℝ :=
  moment (-1) (seedPair s x 0) (dim s + 1)

/-- Rounding to the nearest grid point, half ties to an even numerator. -/
def rounded (B : ℕ) (x : ℝ) : ℝ :=
  let t := x * (2:ℝ)^B
  let k : ℤ := ⌊t⌋
  let f := t - k
  let n := if f < 1/2 ∨ (f = 1/2 ∧ k % 2 = 0) then k else k+1
  (n : ℝ) / 2^B

abbrev Mat (l : ℕ) := Matrix (Fin l) (Fin l) ℝ

def RowBound {l : ℕ} (A : Mat l) (c : ℝ) : Prop := ∀ i, ∑ j, |A i j| ≤ c

def Inverts (s : Seed) (x : Vec (dim s)) (K : Mat (dim s)) : Prop :=
  let J := (jacobian (equations s) x).map (rounded s.bits)
  J*K = 1 ∧ K*J = 1

def radius (s : Seed) : ℝ := ((2 : ℝ)^s.radiusBits)⁻¹
def lip (d : ℕ) : ℝ := (4 * (d : ℝ))^(2*d+6)

def Bounds (s : Seed) (x : Vec (dim s)) : Prop :=
  let ρ := radius s
  let M := lip s.d
  ‖x‖ ≤ 3/2 ∧ (∃ K, Inverts s x K ∧ RowBound K (2^s.u)) ∧
  ‖equations s x‖ ≤ 2^s.v ∧ 2^s.w ≤ |lastMoment s x| ∧
  0 < ρ ∧ ρ < 1/2 ∧ (2:ℝ)^s.u * (2*s.d / (2:ℝ)^s.bits + M*ρ) < 1/2 ∧
  (2:ℝ)^(s.u+s.v) < ρ/2 ∧ M*ρ < 2^s.w

/-- Purely finite checks, including existence of every rounded inverse. -/
def TableChecks : Prop :=
  (∀ d : ℕ, 4 ≤ d → d ≤ 12 → ∃ s ∈ table, s.d = d) ∧
  ∀ s ∈ table, Acceptable s ∧ ∃ x : ℕ → Vec (dim s),
    (∀ i, x 0 i = ((s.z[i.val]?.getD 0 : ℤ) : ℝ) / 2^16) ∧
    (∀ j : ℕ, j < s.steps → ∃ K, Inverts s (x j) K ∧
      ∀ i, x (j+1) i = rounded s.bits (x j i - ∑ k, K i k * equations s (x j) k)) ∧
    Bounds s (x s.steps)

/-- Bounds on an entire box and on the inverse-corrected map on the smaller ball. -/
def Contraction : Prop :=
  ∀ s : Seed, Acceptable s →
    (∀ x y : Vec (dim s), ‖x‖ ≤ 2 → ‖y‖ ≤ 2 →
      RowBound (jacobian (equations s) x - jacobian (equations s) y) (lip s.d*‖x-y‖) ∧
      |lastMoment s x - lastMoment s y| ≤ lip s.d*‖x-y‖) ∧
    ∀ x, Bounds s x → ∀ K, Inverts s x K →
      let A := Metric.closedBall x (radius s)
      let T := fun y : Vec (dim s) => y - fun i => ∑ j, K i j * equations s y j
      MapsTo T A A ∧ (∀ y ∈ A, ∀ z ∈ A, ‖T y-T z‖ ≤ ‖y-z‖/2) ∧
      ∃ y ∈ A, T y = y ∧ equations s y = 0 ∧ (jacobian (equations s) y).det ≠ 0 ∧
        lastMoment s y ≠ 0

/-- Restore β as the last variable. The chart now has rank 2d−2. -/
def seedChart (s : Seed) (y : Vec (dim s + 1)) : Pair :=
  seedPair s (Fin.init y) (y (Fin.last _))

def SeedRank : Prop :=
  ∀ s ∈ table, (∀ y, (seedChart s y).1.natDegree ≤ s.d+1 ∧
    (seedChart s y).2.natDegree ≤ s.d ∧ ends (-1) (seedChart s y).1 ∧
    moment (-1) (seedChart s y) 0 = 2*y (Fin.last _)) ∧
    ∃ x, Regular (-1) (seedChart s) x (2*s.d-2)

end
end SmalePugh.Support.Moments
end

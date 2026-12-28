module

public import SmalePugh.Support.Variations

/-!
# Joint rank and the order of the small parameters (§6.2–6.3)

The closed propositions are obligations for the proof stage. No proof is imported for them.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace SmalePugh.Support.Scales
@[expose] public section

open Polynomial Saddles
variable {m : ℕ}

def node (m : ℕ) (ρ : ℝ) (i : Fin m) : ℝ :=
  let f := fun j : ℕ => ((j : ℝ)+1)*ρ
  let v := ∏ j ∈ Finset.range (m-1), (1-f j)
  if last i then v / (v+∏ j ∈ Finset.range (m-1), f j) else f i.val

def clustered (m : ℕ) (ρ : ℝ) : Pattern m :=
  ⟨∏ i : Fin m, (X-C (node m ρ i)),node m ρ⟩

def Dstar (h : Pattern m) := Real.sqrt (coeffNorm (h.H*h.H.derivative))

/-- Split the two exterior pieces. There are now m+1 intervals. -/
def integralRow (h : Pattern m) (i : Fin (m+1)) (f : Polynomial ℝ) : ℝ :=
  let l : Vector (m+1) := Fin.cons 0 h.t
  let u : Vector (m+1) := Fin.snoc h.t 1
  ∫ t in l i..u i, h.H.eval t ^ 3 * f.eval t

/-- The shortened rows at zero need an invertible change of basis. The last
row shrinks to evaluation at one. The long gap is the penultimate row. -/
def EndpointRows : Prop :=
  ∀ d m : ℕ, Budget d m →
    ∃ A : ℝ → Matrix (Fin (m-1)) (Fin (m-1)) ℝ,
      (∀ᶠ ρ in 𝓝[>] (0 : ℝ), (A ρ).det ≠ 0) ∧
      ∀ f : Polynomial ℝ, f.natDegree ≤ J d m-1 →
        (∀ i : Fin (m-1), Tendsto (fun ρ =>
          ∑ j : Fin (m-1), A ρ i j *
            integralRow (clustered m ρ) ⟨j.val,by omega⟩ f) (𝓝[>] 0) (𝓝 (f.coeff i))) ∧
        Tendsto (fun ρ => integralRow (clustered m ρ) (Fin.last m) f /
          integralRow (clustered m ρ) (Fin.last m) 1) (𝓝[>] 0) (𝓝 (f.eval 1)) ∧
        Tendsto (fun ρ => integralRow (clustered m ρ) ⟨m-1,by omega⟩ f)
          (𝓝[>] 0) (𝓝 (-Moments.beta m 3 f))

def Enlarged (d : ℕ) (h : Pattern m) : Prop :=
  ∀ (v : ℝ) (b : Vector (m+1)) (y : Vector (s d m)),
    ∃ f : Polynomial ℝ, f.natDegree ≤ J d m-1 ∧ (∫ t in (0 : ℝ)..1, f.eval t) = v ∧
      (∀ i, integralRow h i f = b i) ∧ ∀ i,
        (∫ t in (0 : ℝ)..1, h.H.eval t ^ (2*(i.val+1)+2) * f.eval t) = y i

/-- Independence after the endpoint rows. Exponents on f/W are 1,4,5,7,…,2s+3. -/
def ReducedRank : Prop :=
  ∀ d m : ℕ, Budget d m →
    (∀ f : Polynomial ℝ, f.natDegree ≤ J d m-1 →
      ((∀ i : ℕ, i < m-1 → f.coeff i = 0) ∧ f.eval 1 = 0 ↔
        ∃ f₀ : Polynomial ℝ, f = Moments.W m * f₀ ∧ f₀.natDegree ≤ J d m-m-1)) ∧
    ∀ (x y : ℝ) (z : Vector (s d m)), ∃ f₀ : Polynomial ℝ, f₀.natDegree ≤ J d m-m-1 ∧
      Moments.beta m 1 f₀ = x ∧ Moments.beta m 4 f₀ = y ∧
      ∀ i, Moments.beta m (2*i.val+5) f₀ = z i

def U (d : ℕ) (h : Pattern m) (x : Parameters d m) :=
  h.H^k d m * T d x - S d x

/-- The image of U' is all the mean-zero polynomials in the stated degree. -/
def RangeU : Prop :=
  ∀ (d m : ℕ) (h : Pattern m), Budget d m → Good h →
    ∀ f : Polynomial ℝ,
      (Moments.V (J d m) f ↔ ∃ x, U d h x = f) ∧
      (f.natDegree ≤ J d m-1 ∧ (∫ t in (0 : ℝ)..1, f.eval t) = 0 ↔
        ∃ x, (U d h x).derivative = f)

/-- The two integrations by parts. Use either outside piece for the common sign. -/
def ByParts : Prop :=
  ∀ (d m : ℕ) (h : Pattern m) (x : Parameters d m), Budget d m → Good h →
    let B := (h.H^2*S d x).derivative
    let D := (U d h x).derivative
    (∀ i, let u := if last i then 1 else (h.t i+h.t (next i))/2
      gap h i (fun t => |h.H.eval t| * (B.eval t + (g d h).eval t*(T d x).eval t)) =
        -(if 0 < h.H.eval u then (1 : ℝ) else -1)/3 * gap h i (fun t => h.H.eval t ^ 3 * D.eval t)) ∧
    ∀ j : ℕ, 1 ≤ j →
      (∫ t in (0 : ℝ)..1, B.eval t*h.H.eval t ^ (2*j)) +
        2*j*(∫ t in (0 : ℝ)..1, (g d h).eval t * h.H.eval t ^ (2*j) * (T d x).eval t) =
        -(j : ℝ)/(j+1) * ∫ t in (0 : ℝ)..1, h.H.eval t ^ (2*j+2) * D.eval t

/-- Choose ρ after R. No positive lower bound on H(0) is fixed in advance. -/
def ClusterRank : Prop :=
  ∀ d m : ℕ, Budget d m → ∀ R : ℝ, 0 < R → ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
    let h := clustered m ρ
    Good h ∧ Enlarged d h ∧ 2*R < Dstar h / h.H.eval 0 ∧
    ∀ (w : Speeds m) (D : Transit m) (x : Parameters d m),
      Function.Surjective (fderiv ℝ (joint d h w D 0) x)

/-- Choose the moments to split s small roots on each sign while both limiting
offset lists vanish. The same z-nodes work on the two branches. -/
def SplitWithOffsets : Prop :=
  ∀ (d m : ℕ) (h : Pattern m) (w : Speeds m), Budget d m → Good h → Enlarged d h →
    ∀ r : ℝ, 0 < r → ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∃ x : Parameters d m,
      a d h x = 0 ∧ momentRows d h w x (Fin.last _) = 1 ∧
      ∀ σ ∈ signs, (∀ i, gapRow d h w x σ i = 0) ∧
        ∀ j : ℕ, 1 ≤ j → j ≤ s d m → let z := ((j : ℝ)*τ)⁻¹
          limiting d h w x σ z = 0 ∧ deriv (limiting d h w x σ) z ≠ 0 ∧
          ∀ t ∈ Icc (0 : ℝ) 1, Dstar h / Real.sqrt (z+h.H.eval t ^ 2) < r/2

def normalized (p : Pair) : Pair := rescale (scale p) p

/-- Keep the small solutions through the actual independent variations. Rank of
the rescaled rows at fixed θ > 0 gives rank of the actual rows by −2θ³. -/
def Retain : Prop :=
  ∀ (d m : ℕ) (h : Pattern m) (w : Speeds m) sec D u,
    Budget d m → Good h → Enlarged d h → Balanced w → Law h sec D d u →
    ∀ r δ : ℝ, 0 < r → 0 < δ → ∀ᶠ θ in 𝓝[>] (0 : ℝ),
      ∃ x : Both m → Parameters d m,
        let P := fun z => family d h w θ (x z)
        Vary h D d u w (θ^3) P ∧
        ∀ᶠ z in 𝓝 (0 : Both m), close (P z) (starPair h) δ ∧
          Function.Surjective (fderiv ℝ (joint d h w D θ) (x z)) ∧
          momentRows d h w (x z) = momentRows d h w (x 0) ∧
          Normalized (normalized (P z)) ∧
          ∀ σ ∈ signs, ↑(s d m) ≤ (small (normalized (P z)) σ r).encard

/-- Successive limits in θ and the scale of the actual offsets. -/
def Coexistence : Prop :=
  ∀ (d m nStar : ℕ) (h : Pattern m) (w : Speeds m),
    Budget d m → Good h → Enlarged d h → Balanced w →
    (∀ᶠ η in 𝓝[>] (0 : ℝ), Compensated nStar w η) →
    ∀ r R : ℝ, 0 < r → r < R → 2*R < Dstar h / h.H.eval 0 →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ θ in 𝓝[>] (0 : ℝ),
      ∃ x : Parameters d m, let p := normalized (family d h w θ x)
        DegreeLE p d ∧ Normalized p ∧ 0 ∈ isolated p 0 ∧ ∀ σ ∈ signs,
          ↑(s d m) ≤ (small p σ r).encard ∧
          ↑(2^nStar-1 : ℕ) ≤ {z ∈ large p σ R | ∀ t ∈ Icc (0 : ℝ) 1,
            |(path p 0 z t)⁻¹ - σ * |h.H.eval t| / Dstar h| < ε}.encard

/-- Degree arithmetic with m ≍ √d. Constants and threshold precede the radii. -/
def DegreeBudget : Prop :=
  ∀ c₀ : ℝ, 0 < c₀ → ∃ c C₀ : ℝ, 0 < c ∧ 0 < C₀ ∧ ∀ M : ℕ, ∀ᶠ d : ℕ in atTop,
    ∃ m : ℕ, Budget d m ∧ M ≤ m ∧ Real.sqrt d ≤ m ∧ (m : ℝ) ≤ 2*Real.sqrt d ∧
      2*(d : ℝ)-C₀*Real.sqrt d ≤ s d m ∧ growth c d < ↑(2^Growth.size c₀ m-1 : ℕ)

end
end SmalePugh.Support.Scales
end

module

public import SmalePugh.Support.Words

/-!
# Powers, translations and the final three positions (§5.3)

The closed propositions are obligations for the proof stage. No proof is imported for them.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace SmalePugh.Support.Saddles
@[expose] public section

open Growth

/-- One instruction means z ↦ z^p + b. -/
abbrev Program := List (ℝ × ℝ)

def execute (w : Program) (z : ℝ) : ℝ := w.foldl (fun y a => y ^ a.1 + a.2) z

/-- Every prefix, including the empty prefix and the full output, is positive. -/
def Admits (w : Program) (z : ℝ) : Prop :=
  (∀ a ∈ w, 0 < a.1) ∧ ∀ u v : Program, w = u ++ v → 0 < execute u z

def fixed (w : Program) (k : ℝ) : Set ℝ :=
  {z | Admits w z ∧ k * execute w z = z ∧
    ∃ v : ℝ, v ≠ 1 ∧ HasDerivAt (fun r => k * execute w r) v z}

abbrev Vector (m : ℕ) := Fin m → ℝ
abbrev Speeds (m : ℕ) := Fin m → ℝ → ℝ

def powers {m : ℕ} (w : Speeds m) (η σ : ℝ) : Vector m :=
  fun i => Real.exp (σ * η * w i η)

def instructions {m : ℕ} (p b : Vector m) : Program := List.ofFn (fun i => (p i,b i))

def Balanced {m : ℕ} (w : Speeds m) : Prop :=
  (∀ i, AnalyticAt ℝ (w i) 0) ∧ ∀ᶠ η in 𝓝[>] (0 : ℝ), ∏ i, powers w η 1 i = 1

/-- Analytic leading displacement (5.5), with an independent list of exponents
fixed before the translation parameter u. -/
def PowerWord : Prop :=
  ∀ (n : ℕ) (s : Shape) (f : Polynomial ℚ), WellFormed s → Formula n s f →
  ∀ ν ∈ ({-1,0,1} : Set ℝ), ∃ (l : ℕ) (w : Speeds l),
    l ≤ 3*S s*R s^3 ∧ Balanced w ∧
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∃ b : ℝ → Vector l,
      let W := fun u => instructions (powers w η 1) (b u)
      (∀ z : ℝ, 0 < z → ∀ᶠ x in 𝓝 ((0,z) : ℝ × ℝ), Admits (W x.1) x.2) ∧
      Leading (fun u => execute (W u)) (fun _ => id) (R s)
        (fun z => z ^ (1-(R s : ℝ)+η*ν) * evalQ f (z ^ (η/2^n)))

/-- Lemma 5.3 at the stated cost, retaining the input shape at n. -/
def ShortInstructions : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ s : Shape, WellFormed s → Formula n s (gaussian n) →
    ∃ (l : ℕ) (w : Speeds l), l ≤ 3*S s*R s^3 ∧ Balanced w ∧
      ∀ᶠ η in 𝓝[>] (0 : ℝ), ∃ b : Vector l,
        ↑(2^n - 1 : ℕ) ≤ (fixed (instructions (powers w η 1) b) 1).encard

/-- Compensation multiplies the three-step output by the scale accumulated in a lap. -/
def correction (q k a : ℝ) : Program :=
  let c := a*k^((q-1)⁻¹)
  [(1,a),(q,c^q-a^q),(q⁻¹,-c)]

def Compensation : Prop :=
  ∀ q k : ℝ, 0 < q → q ≠ 1 → 0 < k → ∀ I, PositiveInterval I → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ a : ℝ in atTop, (∀ z ∈ I, Admits (correction q k a) z) ∧
      CloseC1 I ε (execute (correction q k a)) (fun z => z/k)

/-- Each active block is followed or preceded on the other sign by the same
positions with reciprocal exponents and zero translations. -/
def Active {m : ℕ} (n l : ℕ) (w : Speeds m) (η : ℝ) : Prop :=
  2*l+3 ≤ m ∧
  (∀ i : Fin m, 2*l ≤ i.val → i.val+3 < m → powers w η 1 i = 1) ∧
  (∀ i : Fin m, (i.val+3 = m → powers w η 1 i = 1) ∧
    (i.val+2 = m → powers w η 1 i = Real.exp η) ∧
    (i.val+1 = m → powers w η 1 i = Real.exp (-η))) ∧
  ∀ σ ∈ signs, let p := powers w η σ
    let block := if σ = 1 then 0 else l
    ∏ i, p i = 1 ∧
    (∏ i ∈ Finset.univ.filter (fun i : Fin m => block ≤ i.val ∧ i.val < block+l), p i) = 1 ∧
    ∃ b : Vector m, (∀ i, (i.val < block ∨ block+l ≤ i.val) → b i = 0) ∧
      ↑(2^n - 1 : ℕ) ≤ (fixed ((instructions p b).take (m-3)) 1).encard

/-- Allow arbitrary positive limiting scale on each sign after reserving three powers. -/
def Compensated {m : ℕ} (n : ℕ) (w : Speeds m) (η : ℝ) : Prop :=
  ∀ σ ∈ signs, (∏ i, powers w η σ i) = 1 ∧ ∀ k : ℝ, 0 < k →
    ∃ b : Vector m, ↑(2^n - 1 : ℕ) ≤ (fixed (instructions (powers w η σ) b) k).encard

def ThreePositions : Prop :=
  ∀ (m n l : ℕ) (w : Speeds m) (η : ℝ), 0 < η → Active n l w η → Compensated n w η

/-- n is n_* in (5.6). The threshold and both growth constants are absolute. -/
def ListsAtSaddles : Prop :=
  ∃ c₀ c : ℝ, 0 < c₀ ∧ 0 < c ∧ ∀ᶠ m : ℕ in atTop, let n := size c₀ m
    growth c m < ↑(2^n-1 : ℕ) ∧
    ∃ (s : Shape) (l : ℕ) (w : Speeds m), WellFormed s ∧ Formula n s (gaussian n) ∧
      6*S s*R s^3 + 3 ≤ m ∧ l ≤ 3*S s*R s^3 ∧ Balanced w ∧
      ∀ᶠ η in 𝓝[>] (0 : ℝ), Active n l w η ∧ Compensated n w η

end
end SmalePugh.Support.Saddles
end

module

public import SmalePugh.Support.Fixed

/-!
# The 45 root templates and two fixed-direction octics (§9.5)

The closed propositions are obligations for the proof stage. No proof is imported for them.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace SmalePugh.Support.Cubic
@[expose] public section

open Polynomial

/-- The rows (9.7) and (9.9), indexed by i−4. -/
def rows8 : Fin 5 → Tuple :=
  ![![-11,-9,-5,-4,2,8,9,10],![-7,-3,-1,1,5,9,10,11],
    ![-5,-1,1,3,4,5,7,11],![-1,1,2,4,5,8,15,16],![1,2,4,5,8,19,30,31]]
def rows7 : Fin 4 → Tuple :=
  ![![-8,-7,-6,0,1,5,6,9],![-6,-2,0,1,10,14,16,17],
    ![-1,0,1,4,5,10,15,16],![0,1,2,4,5,8,13,17]]

def integerRow (i j : ℕ) (h : i+j = 7 ∨ i+j = 8) : Tuple :=
  let k := max i j - 4
  let x := if _h : i+j = 8 then rows8 ⟨k,by omega⟩ else rows7 ⟨k,by omega⟩
  if j ≤ i then x else -x

def initialReal (i j : ℕ) : List ℝ :=
  (List.range i).map (fun l => (l : ℝ)+1) ++
  (List.range j).map (fun l => -((l : ℝ)+1)) ++ List.replicate ((i+j)%2) 0

def imagCount (i j : ℕ) := (6-(i+j))/2

/-- Power sums of the first six roots with 18,18 appended.
Each pair ±k√(−1) contributes −2k² to the second sum. -/
def bstar (i j : ℕ) : ℝ :=
  let x := initialReal i j
  let s := x.sum
  let p := s+36
  let q := (x.map (fun a => a^2)).sum -
    2*(∑ l ∈ Finset.range (imagCount i j), ((l:ℝ)+1)^2) + 2*18^2
  let r := (x.map (fun a => a^3)).sum + 2*18^3
  (1250*r - 375*p*q + 7*p^3)/(108000-750*s)

def template (i j : ℕ) : Polynomial ℝ :=
  if h : i+j = 7 ∨ i+j = 8 then rootPoly (integerRow i j h) else
    ((initialReal i j).map (fun r => X - C r)).prod *
      (∏ l ∈ Finset.range (imagCount i j), (X^2+C (((l:ℝ)+1)^2))) *
      ((X-18)^2+C (bstar i j))

/-- All 47 cases, with the fixed tests distinguished even at the same split. -/
def Target (i j : ℕ) (f : Polynomial ℝ) : Prop :=
  (i+j ≤ 8 ∧ f = template i j) ∨ (i = 3 ∧ j = 3 ∧ f = testA) ∨
    (i = 3 ∧ j = 4 ∧ f = testB)

def solve (f : Polynomial ℝ) : Weights :=
  let e := E 1 1
  let c := 3*f.coeff 7/10
  let T₃ := 5*e*(f.coeff 6-58*c^2/15)/4
  let T₂ := 5*e*f.coeff 4/4 - 2*c^2*T₃
  ![c,T₃,T₂,(5*e*f.coeff 3/8-c*T₂)/N 1,
    -75*e*f.coeff 2/64,-5*e*f.coeff 1/16,-5*e*f.coeff 0/16]

def w₂ (v : Weights) := -105105*v 1/7168
def explicitPair (f : Polynomial ℝ) (δ : ℝ) : Pair :=
  let v := solve f
  (scaled 1 (1/7+δ^2*w₂ v) δ v).pair

def γ (f : Polynomial ℝ) (δ : ℝ) : ℝ := δ^5 * solve f 3
def deltaMax : ℝ := 1/10^160

def separatedRoots (x : Fin 8 → ℂ) : Prop :=
  (∀ i, ‖x i‖ ≤ 31) ∧ ∀ i j, i ≠ j → 1 ≤ ‖x i - x j‖

def rational (x : ℝ) : Prop := ∃ y : ℚ, x = y

/-- Finite algebra only, before any use of ODE estimates. -/
def TemplateChecks : Prop :=
  (∀ i j : ℕ, i+j ≤ 6 → 6 < bstar i j ∧ bstar i j < 80) ∧
  (∀ i j : ℕ, i+j ≤ 8 → let f := template i j
    (∃ x : Fin 8 → ℂ, separatedRoots x ∧ cone x = 0 ∧ f.map (algebraMap ℝ ℂ) = rootPoly x) ∧
    {r : ℝ | 0 < r ∧ f.eval r = 0}.encard = i ∧
    {r : ℝ | r < 0 ∧ f.eval r = 0}.encard = j ∧ (f.eval 0 = 0 ↔ Odd (i+j)) ∧
    (∀ z : ℂ, evalC f z = 0 → ∀ w, ‖w-z‖ = 1/4 → (1:ℝ)/4^8 ≤ ‖evalC f w‖)) ∧
  ∀ i j f, Target i j f → let v := solve f
    f.Monic ∧ f.natDegree = 8 ∧ (∀ t, rational (f.coeff t)) ∧
    monic 1 1 v = f ∧ 1/10^4 < |v 3| ∧ (∀ i, rational (v i)) ∧
    (∀ c ∈ ({v 0,w₂ v,v 2/N 1,v 3,v 4,v 5,v 6} : Set ℝ), |c| < 10^5) ∧
    (∀ δ ∈ Ioc (0 : ℝ) deltaMax, rational δ → RationalCubics (explicitPair f δ)) ∧
    (∀ δ : ℝ, (explicitPair testA δ).1 = Qstar.derivative ∧
      (explicitPair testB δ).2 = C (γ testB δ)*L.derivative)

def Alternates {l : ℕ} (f : Polynomial ℝ) (t : Fin (l+1) → ℝ) : Prop :=
  StrictMono t ∧ (∀ i, 1/10^12 < |f.eval (t i)|) ∧
    ∀ i : Fin l, f.eval (t i.castSucc)*f.eval (t i.succ) < 0

/-- Separate real brackets on either side of zero for testB. -/
def FixedChecks : Prop :=
  Alternates (l := 6) testA ![-1,-1/25,-7/1000,0,1/50,1/2,2] ∧
  Alternates (l := 4) testB ![-3,-3/2,-1/10,-1/50,-1/10^5] ∧
  Alternates (l := 3) testB ![1/10^5,1/10,3/2,3] ∧
  let center : ℂ := 1+43*Complex.I/100
  let f := (testA.map (algebraMap ℝ ℂ)).comp (C center + C (1/100)*X)
  6/1000 < (f.coeff 1).re ∧ (∑ i ∈ (Finset.range 9).erase 1,
    (|(f.coeff i).re| + |(f.coeff i).im|)) < 3/1000

end
end SmalePugh.Support.Cubic
end

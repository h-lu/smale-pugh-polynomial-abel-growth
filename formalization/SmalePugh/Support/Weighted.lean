module

public import SmalePugh.Support.Endpoint

/-!
# Coordinates at an extreme center and the weighted inverse expansion (§9.1)

The closed propositions are obligations for the proof stage. No proof is imported for them.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace SmalePugh.Support.Cubic
@[expose] public section

open Polynomial

/-- In this chart the entries are q,w,h,u,γ,v,a,b, in that order. -/
abbrev Adapt := Fin 8 → ℝ

def primitive (q w h : ℝ) : Polynomial ℝ := C q*M+C w*V+C h*L
def Adapt.Q (x : Adapt) := primitive (x 0) (x 1) (x 2)
def Adapt.P (x : Adapt) := C (x 3)*x.Q + C (x 4)*L + C (x 5)*U
def Adapt.pair (x : Adapt) := fromPQ x.P x.Q (x 6) (x 7)

def adapt (x : Chart) : Adapt :=
  ![x 1*x 2, x 1*x 3+x 0*x 6, x 5+77*x 0*x 6/4, x 0/x 1,
    -x.beta/x 1, -x 6/x 1, x 7, x 8]

def extremePoint (q σ : ℝ) : Adapt := ![q,σ*q/7,0,0,0,0,0,0]
def origin : Adapt := extremePoint 1 1

def N (q : ℝ) := 1024*q/169785
def E (q σ : ℝ) := -σ*131072*q^4/101846745
def m (j : ℕ) (q w h : ℝ) := intL (fun t => (primitive q w h).eval t ^ j)

def Adaptation : Prop :=
  (∀ x : Chart, x.valid → x 1 ≠ 0 → (adapt x).pair = x.data) ∧
  (∀ x : Adapt, x 0 ≠ 0 → ∃ U ∈ 𝓝 (vec x.pair),
    ∃ F : Cubics → Adapt, AnalyticOnNhd ℝ F U ∧ F (vec x.pair) = x ∧
      ∀ y ∈ U, (F y).pair = pair y) ∧
  ∀ q w h : ℝ, m 1 q w h = 0 ∧ m 2 q w h = N q*h ∧
    m 3 q w 0 = 512*q*(q^2-49*w^2)/105105 ∧
    ∀ σ ∈ signs, m 4 q (σ*q/7) 0 = E q σ

/-- c,T₃,T₂,G,v₀,a₀,b₀. The sign σ here selects the quartic, not a solution. -/
abbrev Weights := Fin 7 → ℝ

def scaled (q w δ : ℝ) (v : Weights) : Adapt :=
  let γ := δ^5*v 3
  ![q,w,δ^4*v 2/N q,δ*v 0,γ,γ*δ^6*v 4,γ*δ^7*v 5,γ*δ^8*v 6]

/-- The quadratic-in-γ contribution is N(q)G at z³. -/
def phi (q σ : ℝ) (v : Weights) : Polynomial ℝ :=
  let c := v 0
  let T₃ := v 1
  let T₂ := v 2
  let e := E q σ
  C (-2*v 6) + C (-2*v 5)*X + C (-8*q*v 4/15)*X^2 +
  C (c*T₂+N q*v 3)*X^3 + C (T₂/2+c^2*T₃)*X^4 +
  C (4*c*T₃/3+c^3*e)*X^5 + C (T₃/2+29*c^2*e/12)*X^6 +
  C (25*c*e/12)*X^7 + C (5*e/8)*X^8

def evalC (f : Polynomial ℝ) (z : ℂ) := f.eval₂ (algebraMap ℝ ℂ) z
def monic (q σ : ℝ) (v : Weights) := C (8/(5*E q σ)) * phi q σ v

/-- The cubic relation on the coefficients of a monic octic. -/
def Relation (f : Polynomial ℝ) : Prop :=
  f.coeff 5 = 4/5*f.coeff 7*f.coeff 6 - 147/625*f.coeff 7^3

/-- A local analytic inverse for (q,m₃,m₂) on the chosen branch. -/
def LocalInverse (q₀ σ : ℝ) (f : ℝ × ℝ × ℝ → ℝ) : Prop :=
  AnalyticAt ℝ f (q₀,0,0) ∧ f (q₀,0,0) = σ*q₀/7 ∧
  (∀ᶠ x in 𝓝 ((q₀,0,0) : ℝ × ℝ × ℝ),
    m 3 x.1 (f x) (x.2.2/N x.1) = x.2.1) ∧
  ∀ᶠ x in 𝓝 ((q₀,σ*q₀/7,0) : ℝ × ℝ × ℝ),
    f (x.1,m 3 x.1 x.2.1 x.2.2,m 2 x.1 x.2.1 x.2.2) = x.2.1

abbrev Arguments := ℝ × ℝ × Weights × ℂ

def scaledAt (f : ℝ × ℝ × ℝ → ℝ) (q δ : ℝ) (v : Weights) : Adapt :=
  scaled q (f (q,δ^2*v 1,δ^4*v 2)) δ v

/-- Lemma 9.2. An analytic factor on a full neighborhood, including both
δ = 0 and G = 0. Equality before division specifies the removable quotient. -/
def WeightedExpansion : Prop :=
  ∀ q₀ : ℝ, q₀ ≠ 0 → ∀ σ ∈ signs,
    ∃ f, LocalInverse q₀ σ f ∧ ∀ (v₀ : Weights) (z₀ : ℂ),
      ∃ F : Arguments → ℂ, AnalyticAt ℝ F (q₀,0,v₀,z₀) ∧
        ∀ᶠ x in 𝓝 ((q₀,0,v₀,z₀) : Arguments),
          let q := x.1
          let δ := x.2.1
          let v := x.2.2.1
          let z := x.2.2.2
          let p := (scaledAt f q δ v).pair
          AnalyticAt ℂ (fun w => F (q,δ,v,w)) z ∧
          (backward p 1 (δ*z)).Nonempty ∧
          I p (δ*z) = ((δ^5*v 3*δ^8 : ℝ) : ℂ) * F x ∧
          F (q,0,v,z) = evalC (phi q σ v) z

/-- The seven coefficients free in (9.5), in triangular solution order. -/
def independent (f : Polynomial ℝ) : Weights :=
  ![f.coeff 7,f.coeff 6,f.coeff 4,f.coeff 3,f.coeff 2,f.coeff 1,f.coeff 0]

def Triangular : Prop :=
  ∀ q : ℝ, q ≠ 0 → ∀ σ ∈ signs,
    (∀ v, let f := monic q σ v
      f.natDegree = 8 ∧ f.Monic ∧ Relation f ∧
      Function.Bijective (fderiv ℝ (fun u => independent (monic q σ u)) v)) ∧
    (∀ f : Polynomial ℝ, f.natDegree = 8 → f.Monic → Relation f →
      ∃! v, monic q σ v = f)

end
end SmalePugh.Support.Cubic
end

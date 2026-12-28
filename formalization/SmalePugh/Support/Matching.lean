module

public import SmalePugh.Support.Reference

/-!
# Actual cut differences, affine limit and gluing (Appendix B.3)

The closed propositions are obligations for the proof stage. No proof is imported for them.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace SmalePugh.Support.Growth.Negative
@[expose] public section

variable {L k : ℕ}

/-- Ordered starting times, including both endpoints. -/
def origins (b : Model L k) : Fin (k+2) → ℝ :=
  Fin.cons 0 (Fin.snoc (fun i : Fin k => (b.d (b.neg i)).t) 1)

def Cuts (b : Model L k) (cut : Params k) : Prop :=
  ∀ i : Fin (k+1), cut i ∈ Ioo (origins b i.castSucc) (origins b i.succ) ∧
    ∀ j, cut i ≠ (b.d j).t

def Y (K : ℝ) (P : Polynomial ℝ) (t u : ℝ) : ℝ := (u-P.eval t ^ 2)/(2*K)

def initU (b : Model L k) (χ K : ℝ) (p : Params k) (P : Polynomial ℝ) : Fin (k+2) → ℝ :=
  Fin.cons (P.eval 0 ^ 2 + 2*K*χ*b.c)
    (Fin.snoc (fun i : Fin k => (minusProfile b χ K p i).eval (b.d (b.neg i)).t ^ 2)
      (P.eval 1 ^ 2 + 2*K*χ*b.c))

/-- Record the difference Y(right shot) − Y(left shot) at every common cut.
Each component is computed from two full, positive solutions. -/
def Residual (b : Model L k) (χ K : ℝ) (cut p R : Params k) : Prop :=
  ∃ P, Jets b χ K p P ∧ PositiveLoop P ∧ ∀ i : Fin (k+1),
    let a := origins b i.castSucc
    let c := origins b i.succ
    let v := initU b χ K p P
    ∃ U V, Follows (referenceF b.g P (-1)) a (cut i) (v i.castSucc) U ∧
      Follows (referenceF b.g P (-1)) c (cut i) (v i.succ) V ∧
      (∀ t ∈ Icc a (cut i), 0 < U t) ∧ (∀ t ∈ Icc (cut i) c, 0 < V t) ∧
      R i = Y K P (cut i) (V (cut i)) - Y K P (cut i) (U (cut i))

/-- The constants left after subtracting 2G. The first constant is independent of p. -/
def constants (b : Model L k) (χ : ℝ) (p : Params k) : Fin (k+2) → ℝ :=
  let l := p (Fin.last k)
  Fin.cons (χ*b.c) (Fin.snoc (fun i : Fin k =>
    -p i.castSucc / 2 - 2 * G b χ l (b.d (b.neg i)).t) (χ*b.c - 2*G b χ l 1))

def difference (a : Fin (k+2) → ℝ) : Params k :=
  fun i => a i.succ - a i.castSucc

def limit (b : Model L k) (χ : ℝ) (p : Params k) : Params k :=
  difference (constants b χ p)

/-- Upper triangular derivative with the last column recording variation in mass. -/
def triangle (b : Model L k) (χ : ℝ) (v : Params k) : Params k :=
  let l := v (Fin.last k)
  let Δ := fun t => deriv (fun u => G b χ u t) 0
  Fin.snoc (fun i : Fin k => -v i.castSucc / 2 - 2 * Δ (b.d (b.neg i)).t * l)
    (-2 * Δ 1 * l)

/-- Compose the triangular derivative with the unit lower bidiagonal matrix,
even when k = 0. Only the *limiting* affine map is differentiated. -/
def LimitDerivative : Prop :=
  ∀ (L k : ℕ) (b : Model L k) M w, Setup b M w → ∀ χ : ℝ, 0 < χ →
    ∃ D : Params k ≃L[ℝ] Params k, (∀ v, D v = difference (Fin.cons 0 (triangle b χ v))) ∧
      ∀ p, limit b χ p = D (p - central b χ) ∧ HasFDerivAt (limit b χ) D.toContinuousLinearMap p

/-- Uniform C⁰ convergence of the actual residual on a *fixed* parameter ball.
No convergence of derivatives of finite-K maps is required. -/
def CutConvergence : Prop :=
  ∀ (L k : ℕ) (b : Model L k) M w, Setup b M w → ∀ χ : ℝ, 0 < χ →
    ∃ cut, Cuts b cut ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ), let B := Metric.closedBall (central b χ) r
      ∃ R : ℝ → Params k → Params k,
        (∀ᶠ K in atTop, ContinuousOn (R K) B ∧ ∀ p ∈ B, Residual b χ K cut p (R K p)) ∧
        ∀ ε : ℝ, 0 < ε → ∀ᶠ K in atTop, ∀ p ∈ B, ‖R K p - limit b χ p‖ < ε

/-- Finite-dimensional fixed point step applied to p − D⁻¹R(K,p). -/
def BrouwerStep : Prop :=
  ∀ (k : ℕ) (p₀ : Params k) (r : ℝ) (D : Params k ≃L[ℝ] Params k)
    (R : ℝ → Params k → Params k), 0 < r → let B := Metric.closedBall p₀ r
    (∀ᶠ K in atTop, ContinuousOn (R K) B) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ K in atTop, ∀ p ∈ B, ‖R K p - D (p-p₀)‖ < ε) →
      (∀ᶠ K in atTop, MapsTo (fun p => p - D.symm (R K p)) B B) ∧
      ∃ p : ℝ → Params k, Tendsto p atTop (𝓝 p₀) ∧ ∀ᶠ K in atTop, p K ∈ B ∧ R K (p K) = 0

/-- The glued reference retains all starting data, including the two equal endpoints. -/
def Gluing : Prop :=
  ∀ (L k : ℕ) (b : Model L k) M w, Setup b M w → ∀ χ K : ℝ, 0 < χ → 0 < K →
    ∀ cut p, Cuts b cut → Residual b χ K cut p 0 →
      ∃ P U, Jets b χ K p P ∧ References b.g P U ∧
        ∀ i, U (-1) (origins b i) = initU b χ K p P i

/-- The profile additions at a node in the traversal variable s. -/
def along (b : Model L k) (K : ℝ) (i : Fin L) (s : ℝ) : ℝ :=
  let x := b.d i
  x.t + orient false b.a x.σ x.left * width false b.g x * ell (m b) K x.σ * s

def limitingProfile (b : Model L k) (χ : ℝ) (i : Fin L) (s : ℝ) : ℝ :=
  let x := b.d i
  let v := leading b χ 0 i * width false b.g x ^ m b
  let R₀ := Real.sqrt (-2 * (χ*b.c + 2*G b χ 0 x.t))
  x.letter.2.eval s + if x.σ = 1 then v * s ^ m b else Real.sqrt (2*R₀*v) * s ^ (b.q+2)

/-- First choose χ small, then let K grow. A single P and two *matched*
references produce the required four maps. -/
def SecondConstruction : Prop :=
  ∀ (L k : ℕ) (b : Model L k) M w, Setup b M w →
    ∀ I, PositiveInterval I → ∀ ε : ℝ, 0 < ε → ∀ᶠ χ in 𝓝[>] (0 : ℝ),
    ∃ (p : ℝ → Params k) (P : ℝ → Polynomial ℝ) (U : ℝ → ℝ → ℝ → ℝ),
      Tendsto p atTop (𝓝 (central b χ)) ∧
      (∀ᶠ K in atTop, Jets b χ K (p K) (P K) ∧ References b.g (P K) (U K) ∧
        let F := coupledF b.g (U K) (ell (m b) K)
        let X := coupledX (U K) (ell (m b) K)
        let pair₀ := RationalPair b.g (P K)
        Realization false b.g pair₀ F X ∧
        ∃ T, FourShots false b.a pair₀ F X I T ∧ Approximates false I ε T w) ∧
      ∀ i, ∀ D η : ℝ, 0 < D → 0 < η → ∀ᶠ K in atTop, ∀ s : ℝ, |s| ≤ D →
        let σ := (b.d i).σ
        |Real.sqrt (U K σ (along b K i s)) / ell (m b) K σ - limitingProfile b χ i s| < η

end
end SmalePugh.Support.Growth.Negative
end

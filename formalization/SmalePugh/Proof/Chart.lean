module

public import SmalePugh.Proof.Path

/-!
# Local path charts

The implicit function theorem is applied in the uniform norm. There is no
change of the time interval when the initial value or the coefficients vary.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace SmalePugh.Proof
@[expose] public section

variable {K : Type} [RCLike K] {P : Type}
  [NormedAddCommGroup P] [NormedSpace K P] [CompleteSpace P]
  {U F : Type} [NormedAddCommGroup U] [NormedSpace K U] [CompleteSpace U]
  [NormedAddCommGroup F] [NormedSpace K F] [CompleteSpace F]
  {p : P} {n : ℕ∞ω}

theorem implicit_section {f : P × U → F} {x : U}
    (hf : ContDiffAt K n f (p,x)) (hn : n ≠ 0)
    (hi : Function.Bijective (fderiv K (fun z => f (p,z)) x)) :
    ∃ u : P → U, ContDiffAt K n u p ∧ u p = x ∧
      ∀ᶠ q in 𝓝 p, f (q, u q) = f (p,x) := by
  have hinv : (fderiv K f (p,x) ∘L ContinuousLinearMap.inr K P U).IsInvertible := by
    have he := ((hf.differentiableAt hn).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_right p x)).fderiv
    rw [← he]
    exact ⟨ContinuousLinearEquiv.ofBijective _
      (LinearMap.ker_eq_bot.mpr hi.1) (LinearMap.range_eq_top.mpr hi.2), rfl⟩
  exact ⟨_, hf.contDiffAt_implicitFunction hn hinv, hf.implicitFunction_apply_self hn hinv,
    hf.eventually_apply_implicitFunction hn hinv⟩

namespace Arc
variable {a b : ℝ} {x : Arc a b K}

/-- A scalar time-dependent equation whose linearization acts by pointwise multiplication. -/
theorem solve_local {f : P × Arc a b K → Arc a b K} {r : P → K} {g : Arc a b K}
    (hn : n ≠ 0) (hf : ContDiffAt K n f (p,x)) (hr : ContDiffAt K n r p)
    (hd : ∀ y, fderiv K (fun z => f (p,z)) x y = g*y)
    (hx : x (initial a b) = r p) (hv : Rate x (f (p,x))) :
    ∃ u : P → Arc a b K, ContDiffAt K n u p ∧ u p = x ∧
      ∀ᶠ q in 𝓝 p, u q (initial a b) = r q ∧ Rate (u q) (f (q,u q)) := by
  let H : P × Arc a b K → Arc a b K := fun z => z.2 - J (f z) - const a b (r z.1)
  have hH : ContDiffAt K n H (p,x) := by
    unfold H
    have hJ : ContDiffAt K n (fun z => J (f z)) (p,x) :=
      (J : Arc a b K →L[K] Arc a b K).contDiff.comp_contDiffAt _ hf
    have hr₁ : ContDiffAt K n (fun z : P × Arc a b K => r z.1) (p,x) := hr.comp _ contDiffAt_fst
    have hc : ContDiffAt K n (fun z : P × Arc a b K => const a b (r z.1)) (p,x) :=
      (const a b : K →L[K] Arc a b K).contDiff.comp_contDiffAt _ hr₁
    exact (contDiffAt_snd.sub hJ).sub hc
  have h0 : H (p,x) = 0 := by
    change x - J (f (p,x)) - const a b (r p) = 0
    rw [sub_eq_zero, sub_eq_iff_eq_add, ← hx]
    exact hv.solution
  have hi : Function.Bijective (fderiv K (fun z => H (p,z)) x) := by
    have df : DifferentiableAt K (fun z => f (p,z)) x :=
      (hf.differentiableAt hn).comp x (hasFDerivAt_prodMk_right p x).differentiableAt
    have d := ((hasFDerivAt_id (𝕜 := K) x).sub
      (J.hasFDerivAt.comp x df.hasFDerivAt)).sub_const (const a b (r p))
    have he : fderiv K (fun z => H (p,z)) x = _ := d.fderiv
    rw [he]
    convert invertible g using 1
    ext1 y
    simp [hd]
  obtain ⟨u,hu,he,hq⟩ := implicit_section hH hn hi
  refine ⟨u,hu,he,?_⟩
  filter_upwards [hq] with q h
  change u q - J (f (q,u q)) - const a b (r q) = _ at h
  rw [h0, sub_eq_zero, sub_eq_iff_eq_add] at h
  constructor
  · rw [h, ContinuousMap.add_apply, const_apply, J_initial, add_zero]
  · have hrate : Rate (const a b (r q) + J (f (q,u q))) (f (q,u q)) :=
      ((rate_const _).add (rate_J _)).congr (zero_add _)
    rwa [← h] at hrate

theorem partial_law (A B x y : Arc a b K) :
    fderiv K (law A B) x y = (3*A*x^2 + 2*B*x)*y := by
  have dx := hasFDerivAt_id (𝕜 := K) x
  have he : fderiv K (law A B) x = _ :=
    (((dx.pow 3).const_mul A).add ((dx.pow 2).const_mul B)).fderiv
  rw [he]
  simp [nsmul_eq_mul]
  ring

theorem analytic_ivp {A B : P → Arc a b K} {r : P → K}
    (ha : AnalyticAt K A p) (hb : AnalyticAt K B p) (hr : AnalyticAt K r p)
    (hx : IVP (A p) (B p) (r p) x) :
    ∃ u : P → Arc a b K, AnalyticAt K u p ∧ u p = x ∧
      ∀ᶠ q in 𝓝 p, IVP (A q) (B q) (r q) (u q) := by
  let f : P × Arc a b K → Arc a b K := fun z => law (A z.1) (B z.1) z.2
  have h : ContDiffAt K ω f (p,x) := by
    have hA : ContDiffAt K ω (fun z : P × Arc a b K => A z.1) (p,x) :=
      ha.contDiffAt.comp _ contDiffAt_fst
    have hB : ContDiffAt K ω (fun z : P × Arc a b K => B z.1) (p,x) :=
      hb.contDiffAt.comp _ contDiffAt_fst
    exact (hA.mul (contDiffAt_snd.pow 3)).add (hB.mul (contDiffAt_snd.pow 2))
  obtain ⟨u,hu,he,hq⟩ := solve_local (by simp) h hr.contDiffAt
    (partial_law (A p) (B p) x) hx.1 hx.2
  exact ⟨u,hu.analyticAt,he,hq⟩

theorem E_eq : (E : Arc a b K → Arc a b K) = NormedSpace.exp := by
  funext g
  ext t
  exact (NormedSpace.map_exp (ContinuousMap.evalAlgHom K K t) (continuous_eval_const t) g).symm

omit [CompleteSpace P] in
theorem analytic_E {u : P → Arc a b K} (hu : AnalyticAt K u p) :
    AnalyticAt K (fun y => E (u y)) p := by
  rw [E_eq]
  exact (NormedSpace.exp_analytic _).comp hu

omit [CompleteSpace P] in
theorem analytic_quotient {A B u : P → Arc a b K}
    (ha : AnalyticAt K A p) (hb : AnalyticAt K B p) (hu : AnalyticAt K u p) :
    AnalyticAt K (fun q => quotient (A q) (B q) (u q)) p := by
  have he := analytic_E ((J.analyticAt _).comp ((ha.mul (hu.pow 2)).add (hb.mul hu)))
  exact ((ContinuousMap.evalCLM K (final a b)).analyticAt _).comp
    ((J.analyticAt _).comp (((ha.mul hu).add hb).mul (he.pow 2)))

/-- The continuous diagonal value of the difference quotient. -/
theorem endpoint_derivative {u : K → Arc a b K} {A B : Arc a b K} {r : K}
    (hu : ContinuousAt u r) (hq : ∀ᶠ q in 𝓝 r, IVP A B q (u q)) (t : uIcc a b) :
    HasDerivAt (fun s => u s t)
      (NormedSpace.exp (J (3*A*(u r)^2 + 2*B*u r) t)) r := by
  let w : K → K := fun q => NormedSpace.exp (J (secant A B (u q) (u r)) t)
  have hw : ContinuousAt w r := by
    have hd : ContinuousAt (fun q => secant A B (u q) (u r)) r := by
      unfold secant
      fun_prop
    exact NormedSpace.exp_continuous.continuousAt.comp
      ((ContinuousMap.evalCLM K t).continuous.continuousAt.comp
        (J.continuous.continuousAt.comp hd))
  have he : secant A B (u r) (u r) = 3*A*(u r)^2 + 2*B*u r := by unfold secant; ring
  rw [← he, hasDerivAt_iff_tendsto_slope]
  apply (hw.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin, hq.filter_mono nhdsWithin_le_nhds] with s hs hv
  rw [slope_def_field, hv.diff hq.self_of_nhds, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hs)]

end Arc
end
end SmalePugh.Proof
end

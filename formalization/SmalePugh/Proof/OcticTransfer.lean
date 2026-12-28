module

public import SmalePugh.Proof.RationalParameters
import Mathlib.Tactic.Linarith

/-!
# Realization of a simple octic with nonvanishing transverse coefficient
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Weight
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Cub Inverse Polynomial
open scoped ContDiff


def liftWeights (p : Polynomial ℝ) := unscale 1 1 (independent p)

structure Pattern (p : Polynomial ℝ) (S : Set ℝ) : Prop where
  degree : p.natDegree = 8
  leading : p.Monic
  relation : Relation p
  gamma : liftWeights p 3 ≠ 0
  finite : S.Finite
  roots : ∀ r, p.eval r = 0 ↔ r ∈ S
  simple : ∀ r ∈ S, p.derivative.eval r ≠ 0

variable {f : Triple → ℝ} {p : Polynomial ℝ} {S : Set ℝ}

theorem Pattern.model (h : Pattern p S) : monic 1 1 (liftWeights p) = p :=
  recover_octic one_ne_zero one_sign h.degree h.leading h.relation

theorem Pattern.last (h : Pattern p S) (hz : 0 ∈ S) : liftWeights p 6 = 0 := by
  have he := (h.roots 0).mpr hz
  rw [← coeff_zero_eq_eval_zero] at he
  simp [liftWeights,unscale,independent,he]

theorem realPart_analytic (hf : LocalInverse 1 1 f) (v : Weights) (r : ℝ) :
    AnalyticAt ℝ (Function.uncurry (realPart f)) ((1,0,v),r) := by
  let u := fun x : Parameters × ℝ => (x.1,(x.2:ℂ))
  have hu : AnalyticAt ℝ u ((1,0,v),r) :=
    analyticAt_fst.prod ((Complex.ofRealCLM.analyticAt _).comp analyticAt_snd)
  exact (Complex.reCLM.analyticAt _).comp
    ((expand_family one_ne_zero hf v r).joint.comp (x := ((1,0,v),r)) (f := u) hu)

theorem Pattern.real (h : Pattern p S) (hf : LocalInverse 1 1 f) :
    realPart f (1,0,liftWeights p) = fun t => lead 1 1*p.eval t := by
  funext t
  rw [realPart,expand_zero hf one_sign,phi_eq one_ne_zero one_sign,h.model,evalC_real,
    eval_mul,eval_C,Complex.ofReal_re]

theorem Pattern.motion (h : Pattern p S) (hf : LocalInverse 1 1 f) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ y in 𝓝 ((1,0,liftWeights p) : Parameters), 0 < y.2.1 →
      Control (coords f y).pair y.2.1 R (realPart f y) ∧ ∃ w, Moving S R (realPart f y) w := by
  obtain ⟨R,hR,hr,hc⟩ := expand_control hf _ h.gamma
  rw [h.model] at hr
  have he (r : ℝ) : realPart f (1,0,liftWeights p) r = 0 ↔ r ∈ S := by
    rw [h.real hf,mul_eq_zero,or_iff_right (lead_ne one_ne_zero one_sign),h.roots]
  have hd (r : ℝ) (hr : r ∈ S) : deriv (realPart f (1,0,liftWeights p)) r ≠ 0 := by
    rw [h.real hf,((p.hasDerivAt r).const_mul _).deriv]
    exact mul_ne_zero (lead_ne one_ne_zero one_sign) (h.simple r hr)
  have hm := moving_roots h.finite (realPart_analytic hf (liftWeights p)) he hd
    (fun r hs => hr r ((h.roots r).mpr hs))
  exact ⟨R,hR,(hc.and hm).mono fun _ hy ht => ⟨hy.1 ht,hy.2⟩⟩

theorem D_zero {x : Adapt} (hx : x 7 = 0) : D x.pair 0 = 0 := by
  have hm : mean x.pair.2 = x 7 := by
    rw [Adapt.pair,adapt_P]
    exact prescribed_mean (primitive_ends _ _ _) _
  rw [hx,mean,div_eq_zero_iff,or_iff_left two_ne_zero] at hm
  simpa [D,deflated] using hm

theorem Pattern.transfer (h : Pattern p S) {V : Set Cubics} (hV : V ∈ 𝓝 base)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a : Adapt, vec a.pair ∈ V ∧ RationalCubics a.pair ∧
      (∃ u, Copy a.pair S u) ∧ ∀ r ∈ realZeros a.pair, |scale a.pair*r| < ε := by
  obtain ⟨f,hf⟩ := local_inverse one_ne_zero one_sign
  obtain ⟨R,_,hm⟩ := h.motion hf
  let v := liftWeights p
  have hc := analytic_coords one_ne_zero hf v
  have ht := (smooth_acols.continuous.continuousAt.comp hc.continuousAt).tendsto
  simp only [Function.comp_apply,coords_zero hf.2.1,show extremePoint 1 1 = origin from rfl,
    acols_origin] at ht
  have hs : ContinuousAt (fun y : Parameters => scale (coords f y).pair * (y.2.1*R))
      (1,0,v) := (scale_adapt.continuousAt.comp hc.continuousAt).mul (by fun_prop)
  have hn := hs.eventually (gt_mem_nhds (by simpa using hε))
  obtain ⟨y,⟨h₁,h₂,h₃⟩,hd,hr,hz⟩ := select_rational hf h.gamma (0 ∈ S) h.last
    (hm.and ((ht.eventually (eventually_mem_set.mpr hV)).and hn))
  obtain ⟨hk,w,hw⟩ := h₁ hd
  refine ⟨coords f y,by rw [vec_adapt]; exact h₂,hr,⟨_,hk.copy hw (fun h => D_zero (hz h))⟩,
    fun r h => ?_⟩
  rw [abs_mul,abs_of_nonneg (scale_nonneg _)]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hk.small r h) (scale_nonneg _)) h₃

end
end SmalePugh.Proof.Weight
end

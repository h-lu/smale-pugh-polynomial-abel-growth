module

public import SmalePugh.Proof.RealSections
public import SmalePugh.Proof.Variation
public import SmalePugh.Support.Growth
import Mathlib.Tactic.Linarith

/-!
# Countability of critical parameter values along analytic zero curves
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Generic
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open scoped ContDiff
open MeasureTheory

variable {f : ℝ → ℝ} {x s : ℝ}

theorem near_critical (h : AnalyticAt ℝ f x) :
    ∀ᶠ y in 𝓝 x, deriv f y = 0 → f y = f x := by
  rcases h.deriv.eventually_eq_zero_or_eventually_ne_zero with he|he
  · obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (he.and h.eventually_analyticAt)
    filter_upwards [Metric.ball_mem_nhds _ hr] with y hy _
    refine (convex_ball x r).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (fun _ ht => (hb ht).2.differentiableAt.differentiableWithinAt)
      (fun t ht => ?_) hy (Metric.mem_ball_self hr)
    rw [fderivWithin_of_isOpen Metric.isOpen_ball ht,
      (hb ht).2.differentiableAt.hasDerivAt.hasFDerivAt.fderiv,(hb ht).1]
    ext
    simp
  rw [eventually_nhdsWithin_iff] at he
  filter_upwards [he] with y hy hd
  exact congrArg f (by by_contra hn; exact hy hn hd)

def Singular (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Prop :=
  AnalyticAt ℝ F p ∧ F p = 0 ∧ deriv (fun t => F (p.1,t)) p.2 ≠ 0 ∧
    deriv (fun r => F (r,p.2)) p.1 = 0

theorem critical_graph {F : ℝ × ℝ → ℝ} (hw : HasDerivAt f (deriv f x) x)
    (h : Singular F (x,f x)) (he : ∀ᶠ y in 𝓝 x, F (y,f y) = 0) :
    deriv f x = 0 := by
  obtain ⟨ha,_,hs,hx⟩ := h
  have h₁ : HasDerivAt (fun y => F (x,y)) (fderiv ℝ F (x,f x) (0,1)) (f x) :=
    ha.differentiableAt.hasFDerivAt.comp_hasDerivAt (f x)
      ((hasDerivAt_const _ x).prodMk (hasDerivAt_id' _))
  have h₂ : HasDerivAt (fun y => F (y,f y)) (fderiv ℝ F (x,f x) (1,deriv f x)) x :=
    ha.differentiableAt.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id' x).prodMk hw)
  have he' : (fun y => F (y,f y)) =ᶠ[𝓝 x] (fun _ => 0) := he
  have hz := h₂.unique ((hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq he')
  change deriv (fun t => F (x,t)) (f x) ≠ 0 at hs
  change deriv (fun r => F (r,f x)) x = 0 at hx
  rw [h₁.deriv] at hs
  rw [(partial_first ha.differentiableAt).deriv] at hx
  rw [show ((1,deriv f x) : ℝ × ℝ) = (1,0) + deriv f x • ((0,1) : ℝ × ℝ) by
    ext <;> simp,map_add,map_smul,hx,zero_add,smul_eq_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_right hs

theorem critical_local {F : ℝ × ℝ → ℝ} (h : Singular F (x,s)) :
    ∀ᶠ p in 𝓝 (x,s), Singular F p → p.2 = s := by
  obtain ⟨ha,he,hd,_⟩ := h
  have hi := Weight.scalar_regular ha.curry_right.differentiableAt.hasDerivAt hd
  obtain ⟨w,hw,hw',hw₀⟩ := implicit_section (ha.contDiffAt (n := ω)) (by simp) hi
  rw [he] at hw₀
  obtain ⟨g,_,_,hg,_⟩ := Weight.one_section (g := fun x s => F (x,s)) ha he hd
  have ht : Tendsto (fun y => (y,w y)) (𝓝 x) (𝓝 (x,s)) := by
    rw [← hw']; exact tendsto_id.prodMk_nhds hw.continuousAt.tendsto
  have hg' : ∀ᶠ y in 𝓝 x, g y = w y := (hw₀.and (ht.eventually hg)).mono fun _ hy => hy.2.mp hy.1
  have h₁ := (near_critical hw.analyticAt).and (hw.analyticAt.eventually_analyticAt.and
    (hw₀.eventually_nhds.and hg'))
  filter_upwards [hg,(continuous_fst.tendsto (x,s)).eventually h₁] with ⟨y,t⟩ he hy h
  have ht' : w y = t := hy.2.2.2.symm.trans (he.mp h.2.1)
  subst t
  exact (hy.1 (critical_graph hy.2.1.differentiableAt.hasDerivAt h hy.2.2.1)).trans hw'

end
end SmalePugh.Proof.Generic
end

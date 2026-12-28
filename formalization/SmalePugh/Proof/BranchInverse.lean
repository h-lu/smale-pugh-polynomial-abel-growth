module

public import SmalePugh.Proof.MomentsAnalytic
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The two analytic inverse branches of the moment coordinates
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Weight
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Cub Inverse Polynomial
open scoped ContDiff


abbrev Triple := ℝ × ℝ × ℝ

def discr (x : Triple) : ℝ :=
  49*x.1^2 + 48*(x.2.2/N x.1)^2 - 5150145*x.2.1/(512*x.1)

def root (e : ℝ) (x : Triple) : ℝ := (e*Real.sqrt (discr x) - 4*(x.2.2/N x.1))/49

theorem discr_value (q : ℝ) : discr (q,0,0) = 49*q^2 := by simp [discr]

theorem discr_pos {q : ℝ} (hq : q ≠ 0) : 0 < discr (q,0,0) := by
  rw [discr_value]; positivity

theorem discr_analytic {q : ℝ} (hq : q ≠ 0) : AnalyticAt ℝ discr (q,0,0) := by
  unfold discr N
  apply ContDiffAt.analyticAt
  fun_prop (disch := dsimp; positivity)

theorem root_analytic {q : ℝ} (hq : q ≠ 0) (e : ℝ) : AnalyticAt ℝ (root e) (q,0,0) := by
  have hd : ContDiffAt ℝ ω (fun y => Real.sqrt (discr y)) ((q,0,0) : Triple) :=
    ContDiffAt.sqrt (discr_analytic hq).contDiffAt (discr_pos hq).ne'
  unfold root N
  apply ContDiffAt.analyticAt
  fun_prop (disch := dsimp; positivity)

theorem root_m3 {q : ℝ} (hq : q ≠ 0) {e : ℝ} (he : e^2 = 1) :
    ∀ᶠ x in 𝓝 ((q,0,0) : Triple), m 3 x.1 (root e x) (x.2.2/N x.1) = x.2.1 := by
  filter_upwards [continuous_fst.continuousAt.eventually_ne hq,
    (discr_analytic hq).continuousAt.eventually (lt_mem_nhds (discr_pos hq))] with x hx hx'
  have hw : (49 * root e x + 4*(x.2.2/N x.1))^2 = discr x := by
    rw [root,show 49*((e*√(discr x)-4*(x.2.2/N x.1))/49)+4*(x.2.2/N x.1) =
      e*√(discr x) by ring,mul_pow,he,one_mul,Real.sq_sqrt (le_of_lt hx')]
  unfold discr at hw
  change x.1 ≠ 0 at hx
  have hu : 512*x.1*(5150145*x.2.1/(512*x.1)) = 5150145*x.2.1 :=
    mul_div_cancel₀ _ (by positivity)
  rw [moment_m3]
  linear_combination (hu - 512*x.1*hw) / 5150145

theorem recover_root {q w h : ℝ} (hq : q ≠ 0) {e : ℝ} (he : e^2 = 1)
    (hs : 0 < e*(49*w+4*h)) : root e (q,m 3 q w h,m 2 q w h) = w := by
  have hm : m 2 q w h/N q = h := by rw [d_moment,mul_div_cancel_left₀ _ (N_ne hq)]
  have hd : discr (q,m 3 q w h,m 2 q w h) = (e*(49*w+4*h))^2 := by
    simp only [discr,hm,mul_pow,he,moment_m3]
    field_simp; ring
  simp only [root,hd,hm,Real.sqrt_sq hs.le]
  linear_combination (49*w+4*h)/49 * he

theorem local_inverse {q σ : ℝ} (hq : q ≠ 0) (hσ : σ ∈ signs) : ∃ f, LocalInverse q σ f := by
  have hσ₂ : σ^2 = 1 := by rcases (show σ = 1 ∨ σ = -1 from hσ) with rfl|rfl <;> norm_num
  have hne : σ*q ≠ 0 := mul_ne_zero (by intro h; rw [h] at hσ₂; norm_num at hσ₂) hq
  obtain ⟨e,he,hs⟩ : ∃ e : ℝ, e^2 = 1 ∧ 0 < e*(49*(σ*q/7)+4*0) := by
    rcases lt_or_gt_of_ne hne with h|h
    · exact ⟨-1,by norm_num,by linarith⟩
    exact ⟨1,by norm_num,by linarith⟩
  have h₀ := recover_root hq he (w := σ*q/7) (h := 0) hs
  have h₃ : m 3 q (σ*q/7) 0 = 0 := by rw [m3_zero,div_pow,mul_pow,hσ₂]; ring
  rw [h₃,d_moment,mul_zero] at h₀
  refine ⟨root e,root_analytic hq _,h₀,root_m3 hq he,?_⟩
  have hc : Continuous (fun x : Triple => e*(49*x.2.1+4*x.2.2)) := by fun_prop
  filter_upwards [continuous_fst.continuousAt.eventually_ne hq,
    (hc.tendsto (q,σ*q/7,0)).eventually (lt_mem_nhds hs)] with x hx hx'
  exact recover_root hx he hx'

end
end SmalePugh.Proof.Weight
end

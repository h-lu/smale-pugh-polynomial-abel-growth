module

public import SmalePugh.Proof.ScaledReality
public import SmalePugh.Proof.SevenJacobian
import Mathlib.Tactic.Linarith

/-!
# The implicit section preserving seven vanishing coefficients of the actual inverse
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Weight
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Cub Inverse Polynomial
open scoped ContDiff


def equations (f : Triple → ℝ) (y : ℝ × Weights) : Weights :=
  fun i => (tay (expand f (1,y)) 1 i.val).re / lead 1 1

variable {f : Triple → ℝ} {t : ℝ}

theorem eq_smooth (hf : LocalInverse 1 1 f) (v : Weights) :
    ContDiffAt ℝ ω (equations f) (0,v) := by
  apply contDiffAt_pi.mpr
  intro i
  have h : AnalyticAt ℝ (fun y : ℝ × Weights => tay (expand f (1,y)) 1 i.val) (0,v) :=
    ((expand_family one_ne_zero hf v 1).taylor i.val).comp
      (f := fun y => (1,y)) (x := (0,v)) (analyticAt_const.prod analyticAt_id)
  exact (((Complex.reCLM.analyticAt _).comp h).div analyticAt_const
    (lead_ne one_ne_zero one_sign)).contDiffAt

theorem tay_at_one (hf : LocalInverse 1 1 f) (v : Weights) (j : ℕ) :
    tay (expand f (1,0,v)) 1 j = (lead 1 1:ℂ)*((taylor 1 (monic 1 1 v)).coeff j:ℂ) := by
  have he : expand f (1,0,v) = fun z => (lead 1 1:ℂ)*evalC (monic 1 1 v) z := by
    rw [expand_zero hf one_sign,phi_eq one_ne_zero one_sign]
    funext z; simp [evalC,eval₂_mul]
  rw [he,tay_mul (evalC_analytic _ _),← tay_evalC,Complex.ofReal_one]

theorem eq_zero (hf : LocalInverse 1 1 f) : (fun v => equations f (0,v)) = sevenTaylor := by
  funext v i
  simp only [equations,tay_at_one hf,← Complex.ofReal_mul,Complex.ofReal_re,
    mul_div_cancel_left₀ _ (lead_ne one_ne_zero one_sign),sevenTaylor,taylor_apply,map_one]

theorem seven_section (hf : LocalInverse 1 1 f) (ht : t ∈ Ioo (3:ℝ) 4) (he : spreadPoly t = 0) :
    ∃ v : ℝ → Weights, ContinuousAt v 0 ∧ v 0 = model_v t ∧
      ∀ᶠ d in 𝓝 (0:ℝ), equations f (d,v d) = 0 := by
  have h₀ := congrFun (eq_zero hf) (model_v t)
  rw [model_zeros he] at h₀
  obtain ⟨v,hv,hv',hv''⟩ := implicit_section (eq_smooth hf (model_v t)) (by decide)
    (by rw [eq_zero hf]; exact model_regular ht he)
  exact ⟨v,hv.continuousAt,hv',hv''.mono fun _ h => h.trans h₀⟩

theorem model_next (hf : LocalInverse 1 1 f) (ht : t ∈ Ioo (3:ℝ) 4) (he : spreadPoly t = 0) :
    tay (expand f (1,0,model_v t)) 1 7 ≠ 0 := by
  rw [tay_at_one hf,model_monic he,model_taylor]
  have hs : 1-t ≠ 0 := by linarith [ht.1]
  simp only [coeff_add,coeff_X_pow,coeff_C_mul_X_pow]
  norm_num [lead_ne one_ne_zero one_sign,hs]
  exact_mod_cast hs

theorem seven_order (hf : LocalInverse 1 1 f) (ht : t ∈ Ioo (3:ℝ) 4) (he : spreadPoly t = 0) :
    ∃ v : ℝ → Weights, ContinuousAt v 0 ∧ v 0 = model_v t ∧
      ∀ᶠ d in 𝓝[>] (0:ℝ), d ∈ realDomain (coords f (1,d,v d)).pair ∧
        analyticOrderAt (D (coords f (1,d,v d)).pair) d = 7 := by
  obtain ⟨v,hv,hv',hv''⟩ := seven_section hf ht he
  let y (d : ℝ) : Parameters := (1,d,v d)
  have h : Tendsto y (𝓝[>] 0) (𝓝 (1,0,model_v t)) := by
    rw [← hv']
    exact tendsto_const_nhds.prodMk_nhds (tendsto_nhdsWithin_of_tendsto_nhds
      (tendsto_id.prodMk_nhds hv.tendsto))
  have hg := expand_family one_ne_zero hf (model_v t) 1
  have hn := h.eventually ((hg.taylor 7).continuousAt.eventually_ne (model_next hf ht he))
  have hs := h.eventually ((show Continuous (fun x : Parameters => x.2.2 3)
    by fun_prop).continuousAt.eventually_ne (x := (1,0,model_v t)) (gamma_ne he))
  refine ⟨v,hv,hv',?_⟩
  filter_upwards [self_mem_nhdsWithin,hn,hs,eventually_nhdsWithin_of_eventually_nhds hv'',
    h.eventually (expand_real_tay one_ne_zero hf (model_v t) 1),
    (h.prodMk_nhds tendsto_const_nhds).eventually hg.2,
    (h.prodMk_nhds tendsto_const_nhds).eventually (scaled_real one_ne_zero hf (model_v t) 1)]
    with d hd h₇ hne hw hreal ha ho
  have hd' : d ≠ 0 := (show 0 < d from hd).ne'
  have hu := ho.2 hd' hne
  have he' := ho.1
  change analyticOrderAt (D (coords f (y d)).pair) (d*1) = analyticOrderAt (expand f (y d)) (1:ℝ) at hu
  rw [mul_one,Complex.ofReal_one] at hu
  refine ⟨by simpa [y] using he',hu.trans ?_⟩
  refine (order_eq_iff (j := 7) ha).mpr ⟨?_,h₇⟩
  intro j hj
  have hj' := (div_eq_zero_iff.mp (congrFun hw ⟨j,hj⟩)).resolve_right
    (lead_ne one_ne_zero one_sign)
  have ht' := hreal hd' hne j
  rw [Complex.ofReal_one] at ht'
  rw [← ht',hj',Complex.ofReal_zero]

end
end SmalePugh.Proof.Weight
end

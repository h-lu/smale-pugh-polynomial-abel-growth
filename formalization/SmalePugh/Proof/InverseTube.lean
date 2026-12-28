module

public import SmalePugh.Proof.ParameterShots
public import SmalePugh.Proof.HitTime
public import SmalePugh.Proof.CoefficientSize
import Mathlib.Tactic.Linarith

/-!
# Uniform small complex shots to and from every time on the segment
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section


open scoped ContDiff
variable {K : Type} [RCLike K]

theorem deriv_segment_zero {p : Pair} {a b : ℝ} {X : K → ℝ → K}
    (h : ∀ᶠ r in 𝓝 (0:K), Solves p a b r (X r)) :
    HasDerivAt (fun r => X r b) 1 0 := by
  obtain ⟨u,hu,he,hq⟩ := Arc.analytic_ivp (p := (0:K))
    (A := fun _ => Arc.coeff a b p.1) (B := fun _ => Arc.coeff a b p.2)
    analyticAt_const analyticAt_const analyticAt_id (Arc.ivp_zero _ _)
  have hd := Arc.endpoint_derivative hu.continuousAt hq (Arc.final a b)
  rw [he] at hd
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,add_zero,
    map_zero,ContinuousMap.zero_apply,NormedSpace.exp_zero] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [h,hq] with r hr hv
  exact DFunLike.congr_fun ((Arc.ivp_of_solves hr).unique hv) (Arc.final a b)

theorem near_backward (v : Cubics) {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 1) :
    ∀ᶠ z : ℂ × Cubics × ℝ in 𝓝 ((0:ℂ),v,t), (backward (pair z.2.1) z.2.2 z.1).Nonempty := by
  obtain ⟨V,J,X,hV,hv,hJ,hc,hs,ha,he,h⟩ := abelTubes ℂ 3 v (-1) 1 0 _
    (solves_zero _ _ _)
  have ha₀ := hs left_mem_uIcc
  have ht'' := ht
  have ht' := hs (Icc_subset_uIcc ht)
  have solve (w : Cubics × ℂ) (hw : w ∈ V) (s : ℝ) (hs : s ∈ J) :
      Solves (pair w.1) (-1) s w.2 (X w) := by
    have hd (r : ℝ) (hr : r ∈ uIcc (-1) s) := (h w hw).2 r (hc.uIcc_subset ha₀ hs hr) |>.1
    exact ⟨(h w hw).1,fun r hr => (hd r hr).continuousAt.continuousWithinAt,
      fun r hr => (hd r hr).hasDerivWithinAt⟩
  have hd : HasDerivAt (fun r : ℂ => X (v,r) t) 1 0 :=
    deriv_segment_zero (p := pair v) (a := -1) (X := fun r => X (v,r))
      ((((continuous_const.prodMk continuous_id).tendsto (0:ℂ)).eventually
        (hV.eventually_mem hv)).mono fun _ hw => solve _ hw _ ht')
  let F : (ℂ × Cubics × ℝ) × ℂ → ℂ := fun z => X (z.1.2.1,z.2) z.1.2.2 - z.1.1
  have ha' : AnalyticAt ℝ F (((0:ℂ),v,t),0) := by
    have h₁ : AnalyticAt ℝ (fun z : (ℂ × Cubics × ℝ) × ℂ => ((z.1.2.1,z.2),z.1.2.2))
        (((0:ℂ),v,t),0) :=
      (((analyticAt_fst.comp analyticAt_snd).comp analyticAt_fst).prod analyticAt_snd).prod
        ((analyticAt_snd.comp analyticAt_snd).comp analyticAt_fst)
    exact ((ha _ ⟨hv,ht'⟩).comp h₁).sub (analyticAt_fst.comp analyticAt_fst)
  have hi : Function.Bijective (fderiv ℝ (fun r => F ((0,v,t),r)) 0) := by
    dsimp [F]
    simp only [sub_zero]
    rw [(hd.hasFDerivAt.restrictScalars ℝ).fderiv]
    simp [Function.Bijective,Function.Injective,Function.Surjective]
  obtain ⟨u,hu,h₀,he'⟩ := implicit_section (ha'.contDiffAt (n := ω)) (by simp) hi
  have htend : Tendsto (fun z => (z.2.1,u z)) (𝓝 ((0:ℂ),v,t)) (𝓝 (v,0)) :=
    ((continuous_fst.comp continuous_snd).tendsto _).prodMk_nhds (by simpa only [h₀] using hu.continuousAt.tendsto)
  filter_upwards [he',htend.eventually (hV.eventually_mem hv),
    ((continuous_snd.comp continuous_snd).tendsto _).eventually (hJ.eventually_mem ht')]
      with z hz hw ht
  have hx := reverse_solves (solve _ hw _ ht)
  have he₀ : X (v,0) t = 0 := he (Icc_subset_uIcc ht'')
  simp only [F,he₀,sub_zero,sub_eq_zero] at hz
  dsimp only [Function.comp_apply] at hx
  rw [hz] at hx
  exact ⟨_,hx⟩

end
end SmalePugh.Proof
end

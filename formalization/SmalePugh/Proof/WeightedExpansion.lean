module

public import SmalePugh.Proof.ScaledParameters
import Mathlib.Tactic.Linarith

/-!
# Weighted expansion at an extreme center on the full parameter neighborhood
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Weight
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Cub Inverse Polynomial
open scoped ContDiff


variable {q σ : ℝ} {f : Triple → ℝ}

def backArg (f : Triple → ℝ) (y : Parameters × ℂ) := (coords f y.1, (y.1.2.1:ℂ)*y.2)

theorem adapt_back (x : Adapt) :
    ∀ᶠ y : Adapt × ℂ in 𝓝 (x,0), (backward y.1.pair 1 y.2).Nonempty := by
  have ht : Continuous (fun y : Adapt × ℂ => (acols y.1,y.2)) :=
    (smooth_acols.continuous.comp continuous_fst).prodMk continuous_snd
  simp only [adapt_data]
  exact (ht.tendsto (x,0)).eventually
    (joint_inverse (v := (acols x,0)) (backward_zero _ _)).2

theorem expand_spec (hq : q ≠ 0) (hf : LocalInverse q σ f) (v : Weights) (z : ℂ) :
    ∀ᶠ y in 𝓝 (((q,0,v),z) : Parameters × ℂ),
      (backward (coords f y.1).pair 1 (y.1.2.1*y.2)).Nonempty ∧
      I (coords f y.1).pair (y.1.2.1*y.2) =
        ((y.1.2.1^5*y.1.2.2 3*y.1.2.1^8:ℝ):ℂ)*expand f y.1 y.2 := by
  have ht : Tendsto (backArg f) (𝓝 ((q,0,v),z)) (𝓝 (coords f (q,0,v),0)) := by
    have hc : ContinuousAt (backArg f) ((q,0,v),z) := by
      unfold backArg
      apply ContinuousAt.prodMk
      · exact (analytic_coords hq hf v).continuousAt.comp (f := Prod.fst) (x := ((q,0,v),z)) continuousAt_fst
      · fun_prop
    simpa only [backArg,Complex.ofReal_zero,zero_mul] using! hc.tendsto
  filter_upwards [ht.eventually (adapt_back _),ht.eventually (separate _),
    (continuous_fst.tendsto ((q,0,v),z)).eventually (aligned_coords hq hf v)] with y hb hs ha
  exact ⟨hb,ha.factor_eq y.2 hs⟩

def regroup (y : Arguments) : Parameters × ℂ := ((y.1,y.2.1,y.2.2.1),y.2.2.2)

theorem weightedExpansion : WeightedExpansion := by
  intro q hq σ hσ
  obtain ⟨f,hf⟩ := local_inverse hq hσ
  refine ⟨f,hf,?_⟩
  intro v z
  have ha : AnalyticAt ℝ regroup (q,0,v,z) := by
    apply ContDiffAt.analyticAt
    unfold regroup; fun_prop
  have hu := expand_family hq hf v z
  refine ⟨Function.uncurry (expand f) ∘ regroup,hu.joint.comp (f := regroup) (x := (q,0,v,z)) ha,?_⟩
  have ht := ha.continuousAt.tendsto
  filter_upwards [ht.eventually hu.2,ht.eventually (expand_spec hq hf v z),
    (continuous_fst.tendsto (q,(0:ℝ),v,z)).eventually (branch_zero hf hσ)]
    with ⟨u,d,w,t⟩ h₁ h₂ h₃
  refine ⟨h₁,h₂.1,h₂.2,?_⟩
  change expand f (u,0,w) t = _
  rw [expand,coords_zero h₃]
  exact factor_zero hσ w t

end
end SmalePugh.Proof.Weight
end

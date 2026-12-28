module

public import SmalePugh.Proof.OcticOrders
import Mathlib.Tactic.Linarith

/-!
# Preservation of forward order under the weighted substitution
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

theorem adapt_forward (x : Adapt) :
    ∀ᶠ y : Adapt × ℂ in 𝓝 (x,0), y.2 ∈ domain y.1.pair (-1) := by
  have ht : Continuous (fun y : Adapt × ℂ => (acols y.1,y.2)) :=
    (smooth_acols.continuous.comp continuous_fst).prodMk continuous_snd
  simp only [adapt_data]
  exact (ht.tendsto (x,0)).eventually
    (joint_direct (v := (acols x,0)) (zero_mem _ _)).2

theorem scaled_order (hq : q ≠ 0) (hf : LocalInverse q σ f) (v : Weights) (z : ℂ) :
    ∀ᶠ y in 𝓝 (((q,0,v),z) : Parameters × ℂ),
      let p := (coords f y.1).pair
      let d : ℝ := y.1.2.1
      (d:ℂ)*y.2 ∈ domain p (-1) ∧
      (d ≠ 0 → y.1.2.2 3 ≠ 0 →
        analyticOrderAt (DC p) ((d:ℂ)*y.2) = analyticOrderAt (expand f y.1) y.2) := by
  have ht : Tendsto (backArg f) (𝓝 ((q,0,v),z)) (𝓝 (coords f (q,0,v),0)) := by
    have hc : ContinuousAt (backArg f) ((q,0,v),z) := by
      unfold backArg
      apply ContinuousAt.prodMk
      · exact (analytic_coords hq hf v).continuousAt.comp (f := Prod.fst) (x := ((q,0,v),z)) continuousAt_fst
      · fun_prop
    simpa only [backArg,Complex.ofReal_zero,zero_mul] using! hc.tendsto
  filter_upwards [ht.eventually (adapt_forward _),(expand_spec hq hf v z).eventually_nhds,
    (expand_family hq hf v z).2] with ⟨⟨u,d,w⟩,t⟩ ha hb hc
  let p := (coords f (u,d,w)).pair
  change (d:ℂ)*t ∈ domain p (-1) at ha
  refine ⟨ha,fun hd hw => ?_⟩
  have hl := (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hb
  have h₁ : (backward p 1 (d*t)).Nonempty := hb.self_of_nhds.1
  have h₂ : (fun a : ℂ => I p (d*a)) =ᶠ[𝓝 t]
      (fun a => ((d^5*w 3*d^8:ℝ):ℂ)*expand f (u,d,w) a) := hl.mono fun _ he => he.2
  have hn : d^5*w 3*d^8 ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ hd) hw) (pow_ne_zero _ hd)
  change analyticOrderAt (DC p) (d*t) = _
  rw [← inverse_order ha h₁,← order_mul_arg (Complex.ofReal_ne_zero.mpr hd),
    analyticOrderAt_congr h₂]
  exact constant_factor (Complex.ofReal_ne_zero.mpr hn) hc

theorem scaled_real (hq : q ≠ 0) (hf : LocalInverse q σ f) (v : Weights) (r : ℝ) :
    ∀ᶠ y in 𝓝 (((q,0,v),r) : Parameters × ℝ),
      let p := (coords f y.1).pair
      let d : ℝ := y.1.2.1
      d*y.2 ∈ realDomain p ∧
      (d ≠ 0 → y.1.2.2 3 ≠ 0 →
        analyticOrderAt (D p) (d*y.2) = analyticOrderAt (expand f y.1) y.2) := by
  have ht : Continuous (fun y : Parameters × ℝ => (y.1,(y.2:ℂ))) := by fun_prop
  filter_upwards [(ht.tendsto ((q,0,v),r)).eventually (scaled_order hq hf v r)] with y hy
  dsimp only at *
  rw [← Complex.ofReal_mul] at hy
  have hm := real_iff.mp hy.1
  exact ⟨hm,fun h₁ h₂ => (order_real hm).symm.trans (hy.2 h₁ h₂)⟩

end
end SmalePugh.Proof.Weight
end

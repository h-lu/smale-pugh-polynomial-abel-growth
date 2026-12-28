module

public import SmalePugh.Proof.DiscSaturation
import Mathlib.Tactic.Linarith

/-!
# Uniform reduction of the entire real zero set to a compact scaled interval
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Weight
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Cub Inverse Polynomial
open scoped ContDiff


def realPart (f : Triple → ℝ) (y : Parameters) (r : ℝ) := (expand f y r).re

structure Control (p : Pair) (d R : ℝ) (g : ℝ → ℝ) : Prop where
  positive : 0 < d
  nc : ¬Center p (-1)
  small : ∀ r ∈ realZeros p, |r| ≤ d*R
  domain : ∀ r : ℝ, |r| ≤ R → d*r ∈ realDomain p
  comparison : ∀ r : ℝ, |r| ≤ R → analyticOrderAt (D p) (d*r) = analyticOrderAt g r

theorem joint_local :
    ∀ᶠ δ in 𝓝 (0:ℝ), 0 < δ → ∀ p, NormalizedNoncenter p →
      7 ≤ zeros (DC p) (disc δ) → zeros (DC p) (joined p δ) ≤ 8 := by
  obtain ⟨ρ,hρ,hj⟩ := jointBound
  filter_upwards [gt_mem_nhds hρ] with δ hδ hd p hp
  exact (hj δ ⟨hd,le_of_lt hδ⟩ p hp).2.2

variable {f : Triple → ℝ}

theorem real_part_compare (hf : LocalInverse 1 1 f) (v : Weights) (r : ℝ) :
    ∀ᶠ y in 𝓝 (((1,0,v),r) : Parameters × ℝ),
      y.1.2.1 ≠ 0 → y.1.2.2 3 ≠ 0 →
        analyticOrderAt (expand f y.1) y.2 = analyticOrderAt (realPart f y.1) y.2 := by
  have ht : Continuous (fun y : Parameters × ℝ => (y.1,(y.2:ℂ))) := by fun_prop
  filter_upwards [(ht.tendsto ((1,0,v),r)).eventually (expand_family one_ne_zero hf v r).2,
    (expand_reality one_ne_zero hf v r).eventually_nhds] with ⟨x,s⟩ h hy hd hg
  have ha : AnalyticAt ℂ (expand f x) s := h
  have ha' : AnalyticAt ℝ (realPart f x) s :=
    (Complex.reCLM.analyticAt _).comp
      (ha.restrictScalars.comp (f := Complex.ofReal) (Complex.ofRealCLM.analyticAt _))
  apply order_isometry Complex.isometry_ofReal ha' ha
  filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hy] with t he
  simp only [id_eq] at he
  rw [← Complex.norm_real,realPart,Complex.conj_eq_iff_re.mp (he hd hg)]

theorem expand_control (hf : LocalInverse 1 1 f) (v : Weights) (hv : v 3 ≠ 0) :
    ∃ R : ℝ, 0 < R ∧ (∀ r : ℝ, (monic 1 1 v).eval r = 0 → |r| < R) ∧
      ∀ᶠ y in 𝓝 ((1,0,v) : Parameters), 0 < y.2.1 →
        Control (coords f y).pair y.2.1 R (realPart f y) := by
  obtain ⟨R,hR,hb,he⟩ := expanded_disc hf v
  refine ⟨R,hR,hb,?_⟩
  have hs := compact_uniform (isCompact_closedBall (0:ℂ) R)
    (x := ((1,0,v) : Parameters))
    (P := fun y z => (y.2.1:ℂ)*z ∈ domain (coords f y).pair (-1) ∧
      (y.2.1 ≠ 0 → y.2.2 3 ≠ 0 → analyticOrderAt (DC (coords f y).pair) (y.2.1*z) =
        analyticOrderAt (expand f y) z)) (fun z _ => scaled_order one_ne_zero hf v z)
  have hr := compact_uniform (isCompact_closedBall (0:ℝ) R)
    (x := ((1,0,v) : Parameters))
    (P := fun y t => y.2.1 ≠ 0 → y.2.2 3 ≠ 0 →
      analyticOrderAt (expand f y) t = analyticOrderAt (realPart f y) t)
    (fun r _ => real_part_compare hf v r)
  have hlim : Tendsto (fun y : Parameters => scale (coords f y).pair * (y.2.1 * R))
      (𝓝 (1,0,v)) (𝓝 0) := by
    have ha := scale_adapt.continuousAt.comp (analytic_coords one_ne_zero hf v).continuousAt
    have hc : ContinuousAt (fun y : Parameters => scale (coords f y).pair * (y.2.1*R)) (1,0,v) :=
      ha.mul (by fun_prop)
    simpa using hc.tendsto
  have hn := (show Continuous (fun y : Parameters => y.2.2 3) by fun_prop).continuousAt
    (x := (1,0,v)) |>.eventually_ne hv
  filter_upwards [he,hs,hr,hlim.eventually joint_local,hn] with y hy hu hm hj hg hd
  have hc : Covers (coords f y).pair y.2.1 R (expand f y) :=
    ⟨hy,fun z hz => ⟨(hu z hz).1,(hu z hz).2 hd.ne' hg⟩⟩
  have hp := scale_pos (noncenter_ne (hc.noncenter hR))
  have ht (t : ℝ) (h : |t| ≤ R) := hc.2 t (real_disc.mpr h)
  have hD (t : ℝ) (h : |t| ≤ R) : y.2.1*t ∈ realDomain (coords f y).pair := by
    apply real_iff.mp
    rw [Complex.ofReal_mul]
    exact (ht t h).1
  refine ⟨hd,hc.noncenter hR,hc.all_small (adapt_degree _) hR hd
    (hj (mul_pos hp (mul_pos hd hR))),hD,fun t h => ?_⟩
  rw [← order_real (hD _ h),Complex.ofReal_mul,(ht _ h).2]
  exact hm t (by simpa [Metric.mem_closedBall] using h) hd.ne' hg

end
end SmalePugh.Proof.Weight
end

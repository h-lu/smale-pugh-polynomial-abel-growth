module

public import SmalePugh.Proof.SevenSection
public import SmalePugh.Proof.SeventhBound
public import SmalePugh.Proof.StateCounts
import Mathlib.Tactic.Linarith

/-!
# Attainment of order seven at small nonzero normalized real roots
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Weight
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Cub Inverse Polynomial
open scoped ContDiff


variable {p : Pair} {r s : ℝ}

theorem order_root (hr : r ∈ realDomain p) (ho : analyticOrderAt (D p) r ≠ 0) :
    r ∈ realZeros p :=
  ⟨hr,((show AnalyticAt ℝ (D p) r from analytic_deflated hr).analyticOrderAt_ne_zero).mp ho⟩

theorem noncenter_at (hr : r ∈ realDomain p) (hne : r ≠ 0) (ho : analyticOrderAt (D p) r ≠ ⊤) :
    ¬Center p (-1) := by
  intro hc
  apply ho
  apply analyticOrderAt_eq_top.mpr
  filter_upwards [(return_open p (-1)).eventually_mem hr,eventually_ne_nhds hne] with x hx hx'
  rw [← center_iff_eq.mp hc] at hx
  exact ((closed_deflated hx').mp hx).2

theorem noncenter_ne (h : ¬Center p (-1)) : p ≠ 0 := by
  rintro rfl
  apply h
  have he := pencil_center 0 0 (by simp [Moments.ends])
  simpa [pencil,fromPQ] using! he

theorem normalized (hp : DegreeLE p 3) (hn : ¬Center p (-1)) :
    NormalizedNoncenter (rescale (scale p) p) := by
  have hs := (scale_pos (noncenter_ne hn)).ne'
  exact ⟨(degree_rescale hs p 3).mpr hp,normalize_pair (noncenter_ne hn),
    mt (scale_center hs).mp hn⟩

theorem dilate_order (hs : s ≠ 0) (hr : r ∈ realDomain p) :
    s*r ∈ realDomain (rescale s p) ∧
      analyticOrderAt (D (rescale s p)) (s*r) = analyticOrderAt (D p) r :=
  ⟨(rescale_domain hs).mpr hr,rescale_order hs hr⟩

theorem scale_adapt : Continuous (fun x : Adapt => scale x.pair) := by
  simp only [adapt_data]
  exact (continuous_scale 3).comp smooth_acols.continuous

theorem seven_attain (ε : ℝ) (hε : 0 < ε) :
    ∃ p : Pair, NormalizedNoncenter p ∧
      ∃ r ∈ realZeros p, r ≠ 0 ∧ |r| < ε ∧ analyticOrderAt (D p) r = 7 := by
  obtain ⟨t,ht,he⟩ := model_root
  obtain ⟨f,hf⟩ := local_inverse one_ne_zero one_sign
  obtain ⟨v,hv,hv',ho⟩ := seven_order hf ht he
  let a (d : ℝ) := coords f (1,d,v d)
  have ha : ContinuousAt a 0 :=
    (analytic_coords one_ne_zero hf (v 0)).continuousAt.comp
      (f := fun d => (1,d,v d)) (x := 0) (by fun_prop)
  have hb : ContinuousAt (fun d => |scale (a d).pair*d|) 0 :=
    ((scale_adapt.continuousAt.comp ha).mul continuousAt_id).abs
  have hs : ∀ᶠ d in 𝓝 (0:ℝ), |scale (a d).pair*d| < ε :=
    hb.eventually (gt_mem_nhds (by simpa using hε))
  obtain ⟨d,⟨hr,h₇⟩,hd,hg⟩ := (ho.and ((eventually_mem_set.mpr self_mem_nhdsWithin).and
    (eventually_nhdsWithin_of_eventually_nhds hs))).exists
  have hd' := (show 0 < d from hd).ne'
  have hn : ¬Center (a d).pair (-1) := noncenter_at hr hd' (by rw [h₇]; decide)
  have hne := (scale_pos (noncenter_ne hn)).ne'
  obtain ⟨hr',he'⟩ := dilate_order hne hr
  have ho' := he'.trans h₇
  exact ⟨_,normalized (adapt_degree _) hn,_,order_root hr' (by rw [ho']; decide),
    mul_ne_zero hne hd',hg,ho'⟩

end
end SmalePugh.Proof.Weight
end

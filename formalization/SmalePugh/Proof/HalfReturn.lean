module

public import SmalePugh.Proof.PoleHalf
import Mathlib.Tactic.Linarith

/-!
# A single real analytic germ along the entire reciprocal half-line
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Match
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open scoped unitInterval ContDiff
open Polynomial


variable {a k y : ℝ}

structure Half (a k : ℝ) (H : Data → ℝ) : Prop where
  analytic : ∀ y : ℝ, 0 ≤ y → AnalyticAt ℝ H (base,y)
  flat : Flat H
  initial : H (base,0) = k
  agrees : ∀ z : Data, 0 < z.2 → Agrees a k H z

theorem half_exists (ha : Edge a) (hk : k^2 = 2) : ∃ H, Half a k H := by
  classical
  obtain ⟨G,hG,hflat,he,hg⟩ := pole_half ha hk
  let f (z : Data) := ((z.1,k/z.2),(0:ℝ))
  let S := Segment.domain (abelFamily (K := ℝ) (d := 3)) Prod.snd a
  let E := Segment.endValue (abelFamily (K := ℝ) (d := 3)) Prod.snd a
  let H (z : Data) := if 0 < z.2 ∧ f z ∈ S then E (f z) else G z
  have agree (z : Data) (hy : 0 < z.2) : Agrees a k H z := by
    intro x hx
    have h : f z ∈ S := ⟨x,hx⟩
    rw [show H z = E (f z) from ite_eq_left ⟨hy,h⟩]
    exact Segment.determined (abel_chart ℝ 3 a).2.1 (p := (z.1,k/z.2)) hx
  have hor : G =ᶠ[𝓝 (base,(0:ℝ))] H := by
    filter_upwards [hg] with z hz
    by_cases h : 0 < z.2 ∧ f z ∈ S
    · obtain ⟨x,hx⟩ := h.2
      exact (hz h.1 x hx).trans (agree z h.1 x hx).symm
    · exact (ite_eq_right h).symm
  refine ⟨H,?_,?_,hor.eq_of_nhds.symm.trans he,agree⟩
  · intro y hy
    rcases hy.eq_or_lt with h|h
    · subst y
      exact hG.congr hor
    have hs : f (base,y) ∈ S := ⟨_,model_regular ha hk h⟩
    have hf : AnalyticAt ℝ f (base,y) :=
      (analyticAt_fst.prod (analyticAt_const.div analyticAt_snd h.ne')).prod analyticAt_const
    obtain ⟨hs',he'⟩ := Segment.analytic (abel_chart ℝ 3 a) hs
    apply (he'.comp (f := f) hf).congr
    filter_upwards [continuousAt_snd.eventually (lt_mem_nhds h),hf.continuousAt hs']
      with z hz hw
    exact (ite_eq_left ⟨hz,hw⟩).symm
  · have ht : Tendsto (fun q => (q,(0:ℝ))) (𝓝 base) (𝓝 (base,0)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [hflat,ht.eventually (eventually_eventually_nhds.mpr hor)] with q hq hq'
    apply hq.congr_of_eventuallyEq
    filter_upwards [((tendsto_const_nhds (x := q)).prodMk_nhds tendsto_id).eventually hq'] with t hh using hh.symm

theorem Half.reference {H : Data → ℝ} (h : Half a k H) (ha : Edge a) (hk : k^2 = 2)
    (hy : 0 ≤ y) : H (base,y) = model k y 0 := by
  rcases hy.eq_or_lt with e|e
  · subst y; simp [h.initial,model,PF.W_eval]
  exact h.agrees _ e _ (model_regular ha hk e)

theorem Half.nonzero {H : Data → ℝ} (h : Half a k H) (ha : Edge a) (hk : k^2 = 2)
    (hy : 0 ≤ y) : H (base,y) ≠ 0 := by
  rw [h.reference ha hk hy,model,PF.W_eval]
  exact div_ne_zero (by intro h; rw [h] at hk; norm_num at hk)
    (Real.sqrt_pos.mpr (by nlinarith [sq_nonneg y])).ne'

end
end SmalePugh.Proof.Match
end

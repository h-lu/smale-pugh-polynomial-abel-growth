module

public import SmalePugh.Proof.MovingStart
public import SmalePugh.Proof.BaseShots
import Mathlib.Tactic.Linarith

/-!
# Analytic continuations of the two half returns through reciprocal zero
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Match
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open scoped unitInterval ContDiff
open Polynomial


variable {a k : ℝ}

def Agrees (a k : ℝ) (H : Data → ℝ) (z : Data) : Prop :=
  ∀ x, Solves (pair z.1) a 0 (k/z.2) x → H z = x 0

theorem fixed_section (ha : Edge a) (k : ℝ) :
    ∃ (h : ℝ) (b : Data → ℝ), 0 < h ∧ AnalyticAt ℝ b (base,0) ∧ Flat b ∧
      (∃ x, Clock a k ((base,h),a) x ∧ x 1 = b (base,0)) ∧
      ∀ᶠ z in 𝓝 (base,(0:ℝ)), 0 < z.2 →
        ∃ x c, Clock a k ((z.1,h),c) x ∧ x 1 = b z ∧ z.2 ≤ h ∧ x (z.2/h) = a := by
  obtain ⟨u,ψ,c,hψ,hc,h₀,hflat,hu,he⟩ := section_clocks ha k
  have ht : Tendsto (fun h => ((base,h),a)) (𝓝[>] (0:ℝ)) (𝓝 (initial a)) :=
    ((tendsto_const_nhds.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)).prodMk_nhds tendsto_const_nhds)
  have hpos : ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < h := self_mem_nhdsWithin
  obtain ⟨h,hh,hp,hv⟩ := (hpos.and (ht.eventually
    (hψ.eventually_analyticAt.and (eventually_eventually_nhds.mpr hu)))).exists
  change 0 < h at hh
  let j (z : Data) : Initial := ((z.1,h),z.2)
  let g := ψ ∘ j
  have hj : AnalyticAt ℝ j (base,a) :=
    (analyticAt_fst.prod analyticAt_const).prod analyticAt_snd
  have hg : AnalyticAt ℝ g (base,c (base,0)) := by
    rw [h₀]
    exact AnalyticAt.comp (g := ψ) hp hj
  let b (z : Data) := g (z.1,c z)
  have hb : AnalyticAt ℝ b (base,0) := hg.comp (f := fun z => (z.1,c z)) (analyticAt_fst.prod hc)
  refine ⟨h,b,hh,hb,flat_comp hc hflat hg,?_,?_⟩
  · have hq := hv.self_of_nhds
    exact ⟨_,hq.1,by simp only [b,g,j,Function.comp_apply,h₀]; exact hq.2⟩
  have ht' : Tendsto (fun z : Data => ((z.1,h),c z)) (𝓝 (base,0)) (𝓝 ((base,h),a)) :=
    (continuousAt_fst.tendsto.prodMk_nhds tendsto_const_nhds).prodMk_nhds
      (by simpa only [h₀] using hc.continuousAt.tendsto)
  have hs : Tendsto (fun z => (z,c z)) (𝓝 (base,0)) (𝓝 (initial a)) :=
    tendsto_id.prodMk_nhds (by simpa only [initial,h₀] using hc.continuousAt.tendsto)
  filter_upwards [ht'.eventually hv,hs.eventually hu,he,
    continuousAt_snd.eventually (gt_mem_nhds hh)] with z hz hw hψz hzh hy
  exact ⟨_,_,hz.1,hz.2,hzh.le,hz.1.touches hw.1 hh hy.le hzh.le (hw.2.trans hψz)⟩

theorem pole_half (ha : Edge a) (hk : k^2 = 2) :
    ∃ H : Data → ℝ, AnalyticAt ℝ H (base,0) ∧ Flat H ∧ H (base,0) = k ∧
      ∀ᶠ z in 𝓝 (base,(0:ℝ)), 0 < z.2 → Agrees a k H z := by
  obtain ⟨h,b,hh,hb,hflat,⟨w,hw,he⟩,hv⟩ := fixed_section ha k
  have hm := model_middle ha hk hh hw
  rw [he] at hm
  obtain ⟨N,hN,hsol⟩ := moving_shot hm
  let H (z : Data) := N (z.1,b z)
  have hj : AnalyticAt ℝ (fun z => (z.1,b z)) (base,(0:ℝ)) := analyticAt_fst.prod hb
  refine ⟨H,hN.comp (f := fun z => (z.1,b z)) hj,flat_comp hb hflat hN,?_,?_⟩
  · obtain ⟨x,hx,hs⟩ := hsol.self_of_nhds
    have hl := hs.trans (pathUniqueness ℝ _ _ _ _ _ _ hx hm right_mem_uIcc)
    simpa [H,model,PF.W_eval] using hl
  filter_upwards [hv,hj.continuousAt.eventually hsol] with z hz hs hy x hx
  obtain ⟨v,c,hv',he',hyh,hstart⟩ := hz hy
  obtain ⟨y,hy',he''⟩ := hs
  have ht := hv'.transport ha hk hh hy hyh hstart hx
  have hpos := hv'.maps ha hh hy.le hstart (right_mem_Icc.mpr ((div_le_one hh).mpr hyh))
  have htail := tail_shot hx hpos
  rw [ht,he'] at htail
  exact he''.trans (pathUniqueness ℝ _ _ _ _ _ _ hy' htail right_mem_uIcc)

end
end SmalePugh.Proof.Match
end

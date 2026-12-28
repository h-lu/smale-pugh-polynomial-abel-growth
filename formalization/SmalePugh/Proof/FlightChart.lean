module

public import SmalePugh.Proof.HitTime

/-!
# Analytic terminal points on a vertical section
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof
open Support Support.Planar Support.Flow
public section

variable {f g : BiPoly} {σ a r : ℝ} {J : Set ℝ} {v : Plane} {U : ℝ → Plane}

theorem flight_chart (hJ : IsOpen J) (hσ : σ ≠ 0)
    (h : Passage f g σ ({a} ×ˢ J) (U r) v)
    (hu : AnalyticAt ℝ U r) (hm : ∀ᶠ s in 𝓝 r, U s ∈ {a} ×ˢ J) :
    ∃ Y : ℝ → Plane, AnalyticAt ℝ Y r ∧ Y r = v ∧
      ∀ᶠ s in 𝓝 r, Flight f g σ ({a} ×ˢ J) (U s) (Y s) := by
  obtain ⟨h₀,h₁,_,_,d₀,d₁,T,hT,x,hx,he,hh⟩ := h
  change Follows (fun _ => oriented f g σ) 0 T (U r) x at hx
  obtain ⟨V,W,hV,hU,hW,hc,hs,ha,hd⟩ := evolve_tube hx
  let X : ℝ × ℝ → Plane := fun z => evolve f g σ (U z.1) z.2
  have heq : EqOn (fun t => X (r,t)) x (Icc 0 T) := (uIcc_of_le hT.le) ▸ evolve_eq hx
  have hstart : X (r,0) = U r := evolve_zero _ _ _ _
  have hend : X (r,T) = v := (heq (right_mem_Icc.mpr hT.le)).trans he
  have han (t : ℝ) (ht : t ∈ Icc 0 T) : AnalyticAt ℝ X (r,t) :=
    (ha (U r,t) ⟨hU,hs ((uIcc_of_le hT.le).symm ▸ ht)⟩).comp (f := fun z : ℝ × ℝ => (U z.1,z.2)) (x := (r,t))
      ((hu.comp analyticAt_fst).prod analyticAt_snd)
  let F := fun z => (X z).1
  have hhit (t : ℝ) (ht : t ∈ Icc 0 T) (ht' : (field f g (X (r,t))).1 ≠ 0) :
      ∃ τ : ℝ → ℝ, AnalyticAt ℝ τ r ∧ τ r = t ∧
        (∀ᶠ s in 𝓝 r, F (s,τ s) = F (r,t)) ∧
        ∀ᶠ z in 𝓝 (r,t), F z = F (r,t) ↔ τ z.1 = z.2 := by
    have hf : AnalyticAt ℝ F (r,t) := analyticAt_fst.comp (han _ ht)
    have hdt : HasDerivAt (fun y => F (r,y)) (σ * (field f g (X (r,t))).1) t :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
        (hd _ hU t (hs ((uIcc_of_le hT.le).symm ▸ ht)))
    exact hit_time hf hdt (mul_ne_zero hσ ht')
  obtain ⟨ρ,_,_,_,hρ⟩ := hhit 0 (left_mem_Icc.mpr hT.le) (hstart ▸ d₀)
  obtain ⟨τ,hτ,hτr,hτ',hτu⟩ := hhit T (right_mem_Icc.mpr hT.le) (hend ▸ d₁)
  have hF₀ : F (r,0) = a := by rw [show F (r,0) = (U r).1 from congrArg Prod.fst hstart]; exact h₀.1
  have hF₁ : F (r,T) = a := by rw [show F (r,T) = v.1 from congrArg Prod.fst hend]; exact h₁.1
  have hz : ∀ᶠ s in 𝓝 r, ρ s = 0 := by
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually hρ,hm] with s hs hm'
    exact hs.mp ((show F (s,0) = a from (congrArg Prod.fst (evolve_zero _ _ _ _)).trans hm'.1).trans hF₀.symm)
  have hh' : ∀ᶠ s in 𝓝 r, ∀ t ∈ Ioo 0 (τ s), X (s,t) ∉ {a} ×ˢ J := by
    apply interior_avoids hτ.continuousAt hτr hT (fun t ht => (han t ht).continuousAt)
    · intro t ht
      rw [show X (r,t) = x t from heq (Ioo_subset_Icc_self ht)]
      exact hh _ ht
    · filter_upwards [hρ,continuousAt_fst.eventually hz] with z h₁ h₂ h₃
      exact (h₁.mp ((show F z = a from h₃.1).trans hF₀.symm)).symm.trans h₂
    · filter_upwards [hτu] with z h₁ h₂
      exact (h₁.mp ((show F z = a from h₂.1).trans hF₁.symm)).symm
  let Y := fun s => X (s,τ s)
  have hY : AnalyticAt ℝ Y r :=
    (show AnalyticAt ℝ X (r,τ r) by rw [hτr]; exact han _ (right_mem_Icc.mpr hT.le)).comp (f := fun s => (s,τ s)) (x := r)
      (analyticAt_id.prod hτ)
  have hy : Y r = v := by unfold Y; rw [hτr,hend]
  refine ⟨Y,hY,hy,?_⟩
  have hcF := (field_smooth f g).continuous
  have hmem := hW.mem_nhds (hs right_mem_uIcc)
  filter_upwards [hm,hh',hτ',hu.continuousAt.eventually (hV.eventually_mem hU),
    hτ.continuousAt.eventually (show ∀ᶠ s in 𝓝 (τ r), 0 < s ∧ s ∈ W by
      rw [hτr]; exact (lt_mem_nhds hT : ∀ᶠ s in 𝓝 T, 0 < s).and hmem),
    (hcF.continuousAt.comp hu.continuousAt).fst.eventually_ne d₀,
    (hcF.continuousAt.comp hY.continuousAt).fst.eventually_ne (by simpa only [Function.comp_apply,hy] using d₁),
    hY.continuousAt.snd.eventually (hJ.eventually_mem (by change (Y r).2 ∈ J; rw [hy]; exact h₁.2))]
    with s hms hhs ht hvs hws hds hds' hys
  refine ⟨hms,⟨ht.trans hF₁,hys⟩,hds,hds',τ s,hws.1,evolve f g σ (U s),
    ⟨evolve_zero _ _ _ _,?_,?_⟩,rfl,hhs⟩
  · exact fun t h => (hd _ hvs _ (hc.uIcc_subset (hs left_mem_uIcc) hws.2 h)).continuousAt.continuousWithinAt
  · exact fun t h => (hd _ hvs _ (hc.uIcc_subset (hs left_mem_uIcc) hws.2 h)).hasDerivWithinAt

end
end SmalePugh.Proof
end

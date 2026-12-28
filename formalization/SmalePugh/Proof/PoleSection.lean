module

public import SmalePugh.Proof.PoleClock
import Mathlib.Tactic.Linarith

/-!
# Analytic section through the initial vertical tangent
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

structure Clock (a k : ℝ) (z : Initial) (x : ℝ → ℝ) : Prop where
  origin : x 0 = z.2
  same : ∀ s ∈ I, 0 < a * x s
  signed : ∀ s ∈ I, 0 < a * den k z.1.1 (z.1.2*s) (x s)
  rate : ∀ s ∈ I, HasDerivWithinAt x
    (-z.1.2^2*s/den k z.1.1 (z.1.2*s) (x s)) I s

theorem Clock.cont {z x} (h : Clock a k z x) : ContinuousOn x I :=
  fun s hs => (h.rate s hs).continuousWithinAt

theorem positive_curves {P : Type} [TopologicalSpace P] {p : P} {f : P → Curve ℝ}
    (hf : ContinuousAt f p) (hp : ∀ s : I, 0 < a * f p s) :
    ∀ᶠ z in 𝓝 p, ∀ s : I, 0 < a * f z s := by
  suffices ∀ᶠ z in 𝓝 p, ∀ s ∈ (univ : Set I), 0 < a * f z s by simpa using this
  apply compact_uniform isCompact_univ
  intro s _
  have h : ContinuousAt (fun z : P × I => a * f z.1 z.2) (p,s) :=
    continuousAt_const.mul ((hf.comp continuousAt_fst).eval continuousAt_snd)
  exact h.eventually (lt_mem_nhds (hp s))

theorem clocks (ha : Edge a) (k : ℝ) :
    ∃ (u : Initial → ℝ → ℝ) (g : Initial → ℝ),
      AnalyticAt ℝ g (initial a) ∧ ∀ᶠ z in 𝓝 (initial a),
        Clock a k z (u z) ∧ u z 1 = z.2 + z.1.2^2*g z := by
  obtain ⟨u,hu,he,h⟩ := solve_time ha k
  let d (z : Initial) := (z,u z)
  have hd : AnalyticAt ℝ d (initial a) := analyticAt_id.prod hu
  have hd₀ : d (initial a) = start a := Prod.ext rfl he
  have hv := (analytic_curveDen k _).comp hd
  have hv' : IsUnit (curveDen k (d (initial a))) := by rw [hd₀]; exact den_unit ha k
  have hp := positive_curves (a := a) hu.continuousAt (fun s => by
    rw [he,Curve.const_apply]; rcases ha with rfl|rfl <;> norm_num)
  have hp' := positive_curves (a := a) hv.continuousAt (fun s => by
    rw [Function.comp_apply,hd₀,curveDen_eval]
    change 0 < a * den k base (0*(s:ℝ)) a
    rw [zero_mul]; exact den_base ha k)
  let g (z : Initial) := Curve.J (timePart k (d z)) 1
  have hg : AnalyticAt ℝ g (initial a) := by
    have ht : AnalyticAt ℝ (timePart k) (d (initial a)) := hd₀.symm ▸ analytic_timePart ha k
    exact ((ContinuousMap.evalCLM ℝ (M := ℝ) (1:I)).analyticAt _).comp
      (((Curve.J (E := ℝ)).analyticAt _).comp (ht.comp hd))
  refine ⟨fun z => Curve.out (u z),g,hg,?_⟩
  filter_upwards [h,hp,hp',hv.continuousAt.eventually (Units.isOpen.eventually_mem hv')]
    with z hz hs ht hi
  have hsol := Curve.unit_follows_iff.mp
    (Curve.out_solution (F := fun s t => -z.1.2^2*s/den k z.1.1 (z.1.2*s) t)
      hz (timeField_eval hi))
  refine ⟨⟨hsol.1,?_,?_,hsol.2⟩,?_⟩
  · intro s hmem; rw [Curve.out_mem _ hmem]; exact hs _
  · intro s hmem
    rw [Curve.out_mem _ hmem]
    simpa only [Function.comp_apply,curveDen_eval,d] using ht ⟨s,hmem⟩
  · rw [Curve.out_mem _ (right_mem_Icc.mpr zero_le_one)]
    have hj := DFunLike.congr_fun hz (1:I)
    rw [ContinuousMap.add_apply,Curve.const_apply,timeField,map_smul,ContinuousMap.smul_apply,
      smul_eq_mul] at hj
    exact hj

def Flat (v : Data → ℝ) : Prop :=
  ∀ᶠ q in 𝓝 base, HasDerivAt (fun y => v (q,y)) 0 0

theorem flat_comp {v : Data → ℝ} {g : Data → ℝ} (hv : AnalyticAt ℝ v (base,0))
    (h : Flat v) (hg : AnalyticAt ℝ g (base,v (base,0))) :
    Flat (fun z => g (z.1,v z)) := by
  have hc : ContinuousAt (fun q => (q,v (q,0))) base :=
    continuousAt_id.prodMk (hv.continuousAt.comp (f := fun q => (q,(0:ℝ))) (continuousAt_id.prodMk continuousAt_const))
  filter_upwards [h,hc.eventually hg.eventually_analyticAt] with q hq he
  have hd := (hasDerivAt_const (0:ℝ) q).prodMk hq
  simpa only [show ((0:Cubics),(0:ℝ)) = (0:Data) from rfl,map_zero] using! (he.differentiableAt.hasFDerivAt.comp_hasDerivAt (0:ℝ) hd)

theorem section_clocks (ha : Edge a) (k : ℝ) :
    ∃ (u : Initial → ℝ → ℝ) (ψ : Initial → ℝ) (c : Data → ℝ),
      AnalyticAt ℝ ψ (initial a) ∧ AnalyticAt ℝ c (base,0) ∧ c (base,0) = a ∧ Flat c ∧
      (∀ᶠ z in 𝓝 (initial a), Clock a k z (u z) ∧ u z 1 = ψ z) ∧
      ∀ᶠ z in 𝓝 (base,(0:ℝ)), ψ (z,c z) = a := by
  obtain ⟨u,g,hg,h⟩ := clocks ha k
  let ψ (z : Initial) := z.2 + z.1.2^2 * g z
  have hp : AnalyticAt ℝ ψ ((base,0),a) :=
    analyticAt_snd.add (((analyticAt_snd.comp analyticAt_fst).pow 2).mul hg)
  have he : (fun t => ψ ((base,0),t)) = fun t => t := by funext; simp [ψ]
  have hd : HasDerivAt (fun t => ψ ((base,0),t)) 1 a := he ▸ hasDerivAt_id' a
  obtain ⟨c,hc,hc₀,hc',_⟩ := hit_time hp hd one_ne_zero
  have hr : ∀ᶠ z in 𝓝 (base,(0:ℝ)), ψ (z,c z) = a := by simpa [ψ] using hc'
  refine ⟨u,ψ,c,hp,hc,hc₀,?_,h,hr⟩
  have hh : AnalyticAt ℝ (fun z => g (z,c z)) (base,(0:ℝ)) :=
    AnalyticAt.comp (g := g) (f := fun z => (z,c z))
      (by rw [hc₀]; exact hg) (analyticAt_id.prod hc)
  have ht : Tendsto (fun q => (q,(0:ℝ))) (𝓝 base) (𝓝 (base,0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [ht.eventually hh.eventually_analyticAt,ht.eventually (eventually_eventually_nhds.mpr hr)]
    with q hq hq'
  have hd := (hq.comp (analyticAt_const.prod analyticAt_id)).differentiableAt.hasDerivAt
  have h₀ : HasDerivAt (fun y : ℝ => a-y^2*g ((q,y),c (q,y))) 0 0 := by
    simpa using ((((hasDerivAt_id' (0:ℝ)).fun_pow 2).mul hd).const_sub a)
  apply h₀.congr_of_eventuallyEq
  filter_upwards [((tendsto_const_nhds (x := q)).prodMk_nhds tendsto_id).eventually hq'] with y hy
  exact eq_sub_of_add_eq hy

end
end SmalePugh.Proof.Match
end

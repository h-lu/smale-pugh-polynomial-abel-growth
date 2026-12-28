module

public import SmalePugh.Proof.OvalDriver
public import SmalePugh.Proof.Variation
public import SmalePugh.Proof.Flow
import Mathlib.Tactic.Linarith

/-!
# Analytic return chart on the fixed angular segment

A single chart covers the limiting Abel trajectory, both signs of the
shifted equation and all the nearby regular ovals. The pointwise positivity
conditions are imposed simultaneously on the entire segment.
-/

set_option autoImplicit false
noncomputable section
open Set Real Filter Topology
open scoped ContDiff
namespace SmalePugh.Proof.Oval
open Arc Support Support.Flow Support.Planar
@[expose] public section

def Shot (p : Pair) (s : ℝ) (q : Control) (v : ℝ) : Prop :=
  ∃ x : Path, x start = s ∧ x finish = v ∧ Rate x (driver p q x) ∧
    (∀ t, 0 < scale q x t) ∧ ∀ t, 0 < correction q x t

variable {p : Pair} {r s v δ η : ℝ}

theorem Shot.at_seed (hr : r ∈ domain p 0) (h : Shot p r (seed 0) v) :
    v = ret p 0 r := by
  obtain ⟨x,hi,he,hd,_⟩ := h
  obtain ⟨y,hy,hf⟩ := limiting_path hr
  rw [zero_driver] at hd
  have hx : IVP (weighted p.1) (weighted p.2) r x := ⟨hi,hd⟩
  rw [← he,hx.unique hy,hf]

theorem Shot.shift (hr : r ∈ domain p 0) (h : Shot p r (seed δ) v) :
    ∃ m : ℝ, 0 < m ∧ v - ret p 0 r = δ*m := by
  obtain ⟨x,hi,he,hd,_⟩ := h
  obtain ⟨y,hy,hf⟩ := limiting_path hr
  rw [seed_driver] at hd
  rw [← he,← hf]
  apply shifted_diff (w := rate) full_turn (fun t => weight_nonneg _) _ hy hi hd
  have ht : π/2 ∈ uIcc 0 (2*π) := by
    rw [segment_eq]
    exact ⟨by linarith [pi_pos],by linarith [pi_pos]⟩
  refine ⟨⟨_,ht⟩,?_⟩
  change 0 < weight (π/2)
  rw [weight,sin_pi_div_two]
  norm_num

theorem Shot.to_flight {f g : BiPoly} (hη : 0 < η)
    (hv : field f g = vector p δ η (η^2)) (h : Shot p s (control δ η) v) :
    ∃ u w, height (η^2) u = s ∧ height (η^2) w = v ∧ Flight f g 1 sectionSet u w := by
  obtain ⟨x,hi,he,hd,hs,hr⟩ := h
  rw [← he,← hi]
  have he₀ : x start = out x 0 := (out_initial x).symm
  have he₁ : x finish = out x (2*π) := (out_final x).symm
  rw [he₀,he₁]
  apply flight hv (pow_ne_zero _ hη.ne')
  intro t ht
  have ht' : t ∈ uIcc 0 (2*π) := by rwa [segment_eq]
  obtain ⟨ha,hb,hc⟩ := actual_driver p hη x ⟨t,ht'⟩ (hs _) (hr _)
  have d := hd t ht'
  rw [out_mem _ ht',hc] at d
  rw [out_mem _ ht']
  exact ⟨ha,hb,d.mono segment_eq.ge⟩

theorem local_shots (hr : r ∈ domain p 0) :
    ∃ T : ℝ × Control → ℝ, ContDiffAt ℝ ω T (r,seed 0) ∧
      ∀ᶠ z in 𝓝 (r,seed 0), Shot p z.1 z.2 (T z) := by
  obtain ⟨x,hx,_⟩ := limiting_path hr
  let F : (ℝ × Control) × Path → Path := fun z => driver p z.1.2 z.2
  have hF : ContDiffAt ℝ ω F ((r,seed 0),x) :=
    driver_regular p contDiffAt_fst.snd contDiffAt_snd rfl
  have de : (fun y => F ((r,seed 0),y)) = law (weighted p.1) (weighted p.2) :=
    zero_driver p
  obtain ⟨u,hu,_,hq⟩ := solve_local (r := Prod.fst) (by simp) hF contDiffAt_fst
    (g := 3*weighted p.1*x^2 + 2*weighted p.2*x)
    (by rw [de]; exact partial_law _ _ _) hx.1
    (by change Rate x (driver p (seed 0) x); rw [zero_driver]; exact hx.2)
  let T := fun z => u z finish
  have ht : ContDiffAt ℝ ω T (r,seed 0) :=
    (ContinuousMap.evalCLM ℝ finish : Path →L[ℝ] ℝ).contDiff.comp_contDiffAt _ hu
  have hs : Tendsto (fun z => scale z.2 (u z)) (𝓝 (r,seed 0)) (𝓝 1) := by
    have hc : ContinuousAt (fun z => scale z.2 (u z)) (r,seed 0) :=
      continuousAt_const.add ((c.continuous.continuousAt.comp continuousAt_snd.snd.fst).mul hu.continuousAt)
    simpa using hc.tendsto
  have hc : Tendsto (fun z => correction z.2 (u z)) (𝓝 (r,seed 0)) (𝓝 1) := by
    have h : ContinuousAt (fun z => correction z.2 (u z)) (r,seed 0) :=
      continuousAt_const.sub (continuousAt_snd.snd.snd.snd.mul hu.continuousAt)
    simpa using h.tendsto
  refine ⟨T,ht,?_⟩
  filter_upwards [hq,hs.eventually eventually_positive,hc.eventually eventually_positive]
    with z hz hz₁ hz₂
  exact ⟨u z,hz.1,rfl,hz.2,hz₁,hz₂⟩

theorem return_chart (hr : r ∈ domain p 0) :
    ∃ T : ℝ × Control → ℝ, ∀ᶠ z in 𝓝 (r,seed 0), Shot p z.1 z.2 (T z) ∧
      ContinuousAt T z ∧ AnalyticAt ℝ (fun s => T (s,z.2)) z.1 ∧
      0 < deriv (fun s => T (s,z.2)) z.1 := by
  obtain ⟨T,ht,hq⟩ := local_shots hr
  have heq : (fun s => T (s,seed 0)) =ᶠ[𝓝 r] ret p 0 := by
    have he : Tendsto (fun s : ℝ => (s,seed 0)) (𝓝 r) (𝓝 (r,seed 0)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [he.eventually hq,(return_open p 0).mem_nhds hr] with s hs hd
    exact hs.at_seed hd
  exact ⟨T,hq.and (positive_chart ht (by rw [heq.deriv_eq]; exact deriv_positive hr))⟩

end
end SmalePugh.Proof.Oval
end

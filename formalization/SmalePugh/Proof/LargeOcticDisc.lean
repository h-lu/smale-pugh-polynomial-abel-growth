module

public import SmalePugh.Proof.SeventhAttainment
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Polynomial.Basic

/-!
# Eight zeros in the scaled disc for every nearby parameter
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Weight
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Cub Inverse Polynomial
open scoped ContDiff


open Metric

theorem monomial_zeros {b : ℂ} (hb : b ≠ 0) {R : ℝ} (hR : 0 < R) :
    zeros (fun z => b*z^8) (disc R) = 8 := by
  have hs : {(0:ℂ)} ⊆ disc R := singleton_subset_iff.mpr (mem_closedBall_self hR.le)
  rw [zeros_on hs,zeros_single,constant_factor (f := fun z : ℂ => z^8) hb (analyticAt_id.pow 8)]
  · change analyticOrderAt (id ^ 8 : ℂ → ℂ) 0 = 8
    rw [analyticOrderAt_pow analyticAt_id,analyticOrderAt_id]; norm_num
  intro x _ hx
  exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hx).resolve_left hb)

theorem octic_exterior {p : Polynomial ℝ} (hd : p.natDegree = 8) (hm : p.Monic) :
    ∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, R ≤ ‖z‖ → ‖evalC p z-z^8‖ < ‖z^8‖ := by
  let P := p.map (algebraMap ℝ ℂ)
  have h := (isEquivalent_cobounded_leading_monomial (P := P)).isLittleO.bound
    (by norm_num : (0:ℝ) < 1/2)
  have he : P.natDegree = 8 := (natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective p).trans hd
  have hl : P.leadingCoeff = 1 := hm.map _
  simp only [Pi.sub_apply,he,hl,one_mul,P,eval_map] at h
  obtain ⟨r,_,hr⟩ := hasBasis_cobounded_norm.eventually_iff.mp h
  refine ⟨max 1 r,lt_max_of_lt_left one_pos,fun z hz => ?_⟩
  have hu : 0 < ‖z^8‖ := by rw [norm_pow]; exact pow_pos (lt_of_lt_of_le
    (lt_max_of_lt_left one_pos) hz) _
  exact (hr (le_trans (le_max_right 1 r) hz)).trans_lt (by linarith)

theorem expanded_disc {f : Triple → ℝ} (hf : LocalInverse 1 1 f) (v : Weights) :
    ∃ R : ℝ, 0 < R ∧ (∀ r : ℝ, (monic 1 1 v).eval r = 0 → |r| < R) ∧
      ∀ᶠ y in 𝓝 ((1,0,v) : Parameters), zeros (expand f y) (disc R) = 8 := by
  obtain ⟨hd,hm,_⟩ := octic_shape one_ne_zero one_sign v
  obtain ⟨R,hR,he⟩ := octic_exterior hd hm
  refine ⟨R,hR,?_,?_⟩
  · intro r hr
    by_contra! hn
    have h := he r (by simpa using hn)
    rw [evalC_real,hr,Complex.ofReal_zero,zero_sub,norm_neg] at h
    exact lt_irrefl _ h
  let b : ℂ := lead 1 1
  let g := fun z : ℂ => b*z^8
  have hb : b ≠ 0 := Complex.ofReal_ne_zero.mpr (lead_ne one_ne_zero one_sign)
  have ha : ∀ᶠ y in 𝓝 ((1,0,v) : Parameters), AnalyticOnNhd ℂ (expand f y) (disc R) :=
    compact_uniform (isCompact_closedBall _ _) (P := fun y z => AnalyticAt ℂ (expand f y) z)
      (fun z _ => (expand_family one_ne_zero hf v z).2)
  have hg (z : ℂ) : AnalyticAt ℂ g z := analyticAt_const.mul (analyticAt_id.pow _)
  have hu : ∀ᶠ y in 𝓝 ((1,0,v) : Parameters), ∀ z ∈ sphere (0:ℂ) R,
      ‖expand f y z - g z‖ < ‖g z‖ := by
    apply compact_uniform (isCompact_sphere _ _)
    intro z hz
    have hc : ContinuousAt (fun y : Parameters × ℂ => g y.2) ((1,0,v),z) :=
      (hg z).continuousAt.comp (x := (((1,0,v),z) : Parameters × ℂ)) (f := Prod.snd) continuousAt_snd
    refine ((expand_family one_ne_zero hf v z).joint.continuousAt.sub hc).norm
      |>.eventually_lt hc.norm ?_
    change ‖expand f (1,0,v) z - b*z^8‖ < ‖b*z^8‖
    have h₀ : expand f (1,0,v) z = b*evalC (monic 1 1 v) z := by
      rw [expand_zero hf one_sign,phi_eq one_ne_zero one_sign]; simp [evalC,eval₂_mul,b]
    rw [h₀,← mul_sub,norm_mul,norm_mul]
    exact mul_lt_mul_of_pos_left (he z (by rw [mem_sphere,dist_zero_right] at hz; exact hz.ge))
      (norm_pos_iff.mpr hb)
  filter_upwards [ha,hu] with y hy hu'
  exact (rouche g _ _ R hR (fun z _ => hg z) hy hu').1.trans (monomial_zeros hb hR)

end
end SmalePugh.Proof.Weight
end

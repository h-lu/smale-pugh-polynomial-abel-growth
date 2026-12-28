module

public import SmalePugh.Proof.Active
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Reciprocal returns at the two infinities

The large-height asymptotic follows from the analytic divided Abel
displacement at zero. Uniform smallness of the full Abel path also yields
a uniform lower bound on the distance of the reciprocal from its pole.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Compress
open Support Support.Compression Support.Planar
@[expose] public section

def terminal (p : Pair) (s : ℝ) := (ret p 0 s⁻¹)⁻¹

variable {p : Pair} {s σ : ℝ}

theorem small_nonzero (p : Pair) :
    ∀ᶠ r : ℝ in 𝓝 0, r ∈ domain p 0 ∧
      ∀ t ∈ uIcc (0:ℝ) 1, |path p 0 r t| < 1 := by
  filter_upwards [near_path (zero_mem p 0) one_pos] with r hr
  refine ⟨hr.1,fun t ht => ?_⟩
  simpa only [path_zero p 0 ht,sub_zero,Real.norm_eq_abs] using hr.2 t ht

theorem deflated_mean (p : Pair) : deflated p 0 (0:ℝ) = meanB p := by
  rw [deflated,ite_eq_left rfl]
  rfl

theorem tail_limit (p : Pair) :
    Tendsto (fun r : ℝ => terminal p r⁻¹ - r⁻¹) (𝓝[≠] 0) (𝓝 (-meanB p)) := by
  have h : Tendsto (deflated p 0) (𝓝[≠] (0:ℝ)) (𝓝 (meanB p)) :=
    deflated_mean p ▸ (analytic_deflated (zero_mem p 0)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have ht : Tendsto (fun r : ℝ => 1+r*deflated p 0 r) (𝓝[≠] 0) (𝓝 1) := by
    simpa only [id_eq,zero_mul,add_zero] using
      ((tendsto_id.mono_left nhdsWithin_le_nhds).mul h).const_add 1
  apply (show Tendsto (fun r : ℝ => -deflated p 0 r/(1+r*deflated p 0 r)) (𝓝[≠] 0)
    (𝓝 (-meanB p)) by simpa using! h.neg.div ht one_ne_zero).congr'
  filter_upwards [self_mem_nhdsWithin,ht.eventually (eventually_ne_nhds one_ne_zero)]
    with r hr hne
  have hr' : r ≠ 0 := hr
  have he : ret p 0 r = r*(1+r*deflated p 0 r) := by
    rw [ret_eq_linear_quadratic]
    ring
  rw [terminal,inv_inv,he]
  rw [div_eq_mul_inv,mul_inv]
  apply mul_left_cancel₀ hr'
  rw [mul_sub,← mul_assoc r r⁻¹, mul_inv_cancel₀ hr']
  linear_combination -mul_inv_cancel₀ hne

theorem terminal_active (hs : 0 < σ*s) (hσ : σ ∈ signs) (hd : s⁻¹ ∈ domain p 0)
    (hp : ∀ t ∈ uIcc (0:ℝ) 1, |path p 0 s⁻¹ t| < 1) :
    ContinuousAt (terminal p) s ∧ ∃ x, Follows (active p) 0 1 s x ∧ x 1 = terminal p s ∧
      ∀ t ∈ Icc (0:ℝ) 1, 1 ≤ σ*(x t-q p t) := by
  have hn : s ≠ 0 := right_ne_zero_of_mul hs.ne'
  obtain ⟨hsg,hv⟩ := (reciprocalLaw p s⁻¹ (inv_ne_zero hn)).1 _ (path_solves hd)
  rw [inv_inv] at hv
  have hor (t) (ht : t ∈ Icc (0:ℝ) 1) : 0 < σ*path p 0 s⁻¹ t := by
    have h := mul_pos hs (hsg t ht)
    rwa [← mul_assoc, mul_inv_cancel_right₀ hn] at h
  have h₁ : ret p 0 s⁻¹ ≠ 0 := right_ne_zero_of_mul (hor _ (right_mem_Icc.mpr zero_le_one)).ne'
  have hc : ContinuousAt (fun y : ℝ => ret p 0 y⁻¹) s :=
    (analytic_ret hd).continuousAt.comp (continuousAt_id.inv₀ hn)
  refine ⟨hc.inv₀ h₁,_,center hv,by simp [terminal,ret],fun t ht => ?_⟩
  have ht' : t ∈ uIcc (0:ℝ) 1 := by rwa [uIcc_of_le zero_le_one]
  have hσ' : σ⁻¹ = σ := inv_eq_of_mul_eq_one_left (sign_sq hσ)
  have he : 1 ≤ (σ*path p 0 s⁻¹ t)⁻¹ := (one_le_inv₀ (hor t ht)).mpr
    (by rw [← unit_sign hσ (hor t ht)]; exact (hp _ ht').le)
  simpa only [add_sub_cancel_right,mul_inv_rev,hσ',mul_comm] using he

theorem tails (hm : meanB p ≠ 0) :
    ∃ R : ℝ, 0 < R ∧ ∀ σ ∈ signs, ∀ s, R ≤ σ*s →
      ContinuousAt (terminal p) s ∧
      (terminal p s-s)*meanB p < 0 ∧ |terminal p s-s| < |meanB p|+1 ∧
      ∃ x, Follows (active p) 0 1 s x ∧ x 1 = terminal p s ∧
        ∀ t ∈ Icc (0:ℝ) 1, 1 ≤ σ*(x t-q p t) := by
  have hlim := tail_limit p
  have hn : -meanB p * meanB p < 0 := by rw [neg_mul]; exact neg_neg_of_pos (mul_self_pos.mpr hm)
  have hb : |-meanB p| < |meanB p| + 1 := by rw [abs_neg]; exact lt_add_of_pos_right _ one_pos
  have h := eventually_nhdsWithin_iff.mp
    (((hlim.mul_const _).eventually (gt_mem_nhds hn)).and
      (hlim.abs.eventually (gt_mem_nhds hb)))
  obtain ⟨ε,hε,hsmall⟩ := Metric.eventually_nhds_iff.mp ((small_nonzero p).and h)
  refine ⟨ε⁻¹+1,by positivity,?_⟩
  intro σ hσ s hs
  have hpos : 0 < σ*s := lt_of_lt_of_le (by positivity) hs
  have hn : s ≠ 0 := right_ne_zero_of_mul hpos.ne'
  have hdist : dist s⁻¹ 0 < ε := by
    rw [Real.dist_eq,sub_zero,abs_inv,unit_sign hσ hpos,inv_lt_comm₀ hpos hε]
    exact (lt_add_of_pos_right _ one_pos).trans_le hs
  obtain ⟨⟨hd,hp⟩,hv⟩ := hsmall hdist
  obtain ⟨hc,hx⟩ := terminal_active hpos hσ hd hp
  have htail := hv (inv_ne_zero hn)
  simp only [inv_inv] at htail
  exact ⟨hc,htail.1,htail.2,hx⟩

end
end SmalePugh.Proof.Compress
end

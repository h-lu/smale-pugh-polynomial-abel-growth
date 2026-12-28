module

public import SmalePugh.Proof.LensClamp
public import SmalePugh.Proof.Preparation
import Mathlib.Tactic.Linarith

/-!
# Positive reference brackets for small exponents
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof
open Support Support.Planar Support.Lens
public section

theorem stable_bracket {T : ℝ → ℝ} {I : ℝ × ℝ} (hb : Bracket (fun r => T r - r) I) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ R : ℝ → ℝ, ContinuousOn R (Icc I.1 I.2) →
      (∀ r ∈ Icc I.1 I.2, |R r - T r| < ε) → Bracket (fun r => R r - r) I := by
  let f := fun z : ℝ × ℝ => (z.1 - I.1)*(z.2 - I.2)
  have h : Continuous f := by unfold f; fun_prop
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp
    ((h.continuousAt (x := (T I.1,T I.2))).preimage_mem_nhds (gt_mem_nhds hb.2.2))
  refine ⟨ε,hε,fun R hc hR => ⟨hb.1,hc.sub continuousOn_id,?_⟩⟩
  apply he (a := (R I.1,R I.2))
  rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  exact max_lt (hR _ (left_mem_Icc.mpr hb.1.le)) (hR _ (right_mem_Icc.mpr hb.1.le))

namespace Lens

variable {p : Pair} {l u α : ℝ} {I : ℝ × ℝ} {T : ℝ → ℝ}

theorem defect_path (hl : 0 < l) (hα : 0 ≤ α) {v : ℝ → ℝ}
    (hc : ContinuousOn v (Icc 0 1)) (hv : ∀ t ∈ Icc (0:ℝ) 1, l ≤ v t) (p : Pair) :
    ContinuousOn (fun t => clipped p l α t (v t) - reciprocal p t (v t)) (Icc 0 1) := by
  have hn : ∀ t ∈ Icc (0:ℝ) 1, v t ≠ 0 := fun t ht => (hl.trans_le (hv t ht)).ne'
  have h₁ := p.1.continuous.continuousOn (s := Icc 0 1)
  have h₂ := p.2.continuous.continuousOn (s := Icc 0 1)
  have hw := (weight_cont hα).continuousOn (s := Icc 0 1)
  have hw' := (weight_cont (mul_nonneg two_pos.le hα)).continuousOn (s := Icc 0 1)
  apply (((hw.neg.mul h₂).sub ((hw'.mul h₁).div hc hn)).sub
    (h₂.neg.sub (h₁.div hc hn))).congr
  intro t ht
  simp only [clipped_eq,max_eq_left (hv t ht),reciprocal,Pi.sub_apply,Pi.neg_apply,
    Pi.mul_apply,Pi.div_apply]

theorem positive_reference (hl : 0 < l) (hlu : l < u)
    (hb : ScalarBracket (reciprocal p) (univ ×ˢ Ioo l u) I T) :
    ∀ᶠ α in 𝓝[>] (0:ℝ), ∃ R, Reference p true α 0 I R := by
  have hl' := half_pos hl
  obtain ⟨K,hK⟩ := clipped_regular p hl'
  obtain ⟨ε,hε,hs⟩ := stable_bracket hb.1
  have hlim := (Scalar.error_limit K (1-0)).comp (defect_limit p (l/2))
  have hm := lt_min hε (lt_min hl' one_pos)
  filter_upwards [self_mem_nhdsWithin,hlim (gt_mem_nhds hm)] with α hα he
  have hα' := (show 0 < α from hα).le
  obtain ⟨X,hX,hc⟩ := (hK α hα').family zero_le_one
  let x := fun r => X (r,0)
  let R := fun r => x r 1
  have hR : Continuous R := (hc 1 (right_mem_Icc.mpr zero_le_one)).comp
    (continuous_id.prodMk continuous_const)
  have hgood (r : ℝ) (hr : r ∈ Icc I.1 I.2) :
      |R r - T r| < ε ∧ EndAt (target p true α 0) (univ ×ˢ Ioo (l/2) (u+1)) r (R r) := by
    obtain ⟨v,hv,hT,hu⟩ := hb.2 r hr
    have hy : Follows (clipped p (l/2) α) 0 1 r (x r) := by
      simpa only [Scalar.shift_zero] using hX (r,0)
    have hlv (t) (ht : t ∈ Icc (0:ℝ) 1) : l/2 ≤ v t :=
      (half_lt_self hl).le.trans (hu t ht).2.1.le
    have hclose (t) (ht : t ∈ Icc (0:ℝ) 1) :
        |x r t-v t| < min ε (min (l/2) 1) := by
      rw [← Real.dist_eq]
      exact (Scalar.integral_stability (hK _ hα').lip hv hy (defect_cont p _ hα').continuousOn
        (defect_path hl' hα' (Scalar.on_segment zero_le_one hv).1 hlv p)
        (fun t ht => clipped_defect p hl' hα' ht (hlv t ht)) t ht).trans_lt he
    have hmem (t) (ht : t ∈ Icc (0:ℝ) 1) : x r t ∈ Ioo (l/2) (u+1) := by
      obtain ⟨hsmall,hlarge⟩ := lt_min_iff.mp (lt_min_iff.mp (hclose t ht)).2
      exact ⟨by linarith [(abs_lt.mp hsmall).1,(hu t ht).2.1],
        by linarith [(abs_lt.mp hlarge).2,(hu t ht).2.2]⟩
    refine ⟨?_,x r,⟨hy.1,hy.2.1,?_⟩,rfl,fun t ht => ⟨mem_univ _,hmem t ht⟩⟩
    · rw [← hT]
      exact (lt_min_iff.mp (hclose 1 (right_mem_Icc.mpr zero_le_one))).1
    · intro t ht
      have h := hy.2.2 t ht
      rw [clipped,max_eq_left (hmem t (by rwa [← uIcc_of_le zero_le_one])).1.le] at h
      exact h
  refine ⟨R,l/2,u+1,hl',by linarith,fun h => hl'.not_ge h.1,
    hs R hR.continuousOn (fun r hr => (hgood r hr).1),fun r hr => (hgood r hr).2⟩

theorem positive_height {N : ℕ} (hm : meanB p ≠ 0) (I : Fin N → ℝ × ℝ)
    (hb : ∀ i, ∃ l u, 0 < l ∧ l < u ∧
      ∃ T, ScalarBracket (reciprocal p) (univ ×ˢ Ioo l u) (I i) T) :
    ∃ α, Mode true α 0 ∧ areaLimit p true α ≠ 0 ∧ ∀ i, ∃ R, Reference p true α 0 (I i) R := by
  have h : ∀ᶠ α in 𝓝[>] (0:ℝ), ∀ i, ∃ R, Reference p true α 0 (I i) R := by
    apply eventually_all.mpr
    intro i
    obtain ⟨l,u,hl,hlu,T,hT⟩ := hb i
    exact positive_reference hl hlu hT
  have ha : Tendsto (areaLimit p true) (𝓝[>] 0) (𝓝 (-meanB p)) :=
    (weighted_limit p.2.continuous).neg
  have ht : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop
  obtain ⟨n,hn,he,hf⟩ := ((eventually_ge_atTop 1).and
    (ht.eventually ((ha.eventually (eventually_ne_nhds (neg_ne_zero.mpr hm))).and h))).exists
  exact ⟨_,⟨rfl,n,hn,rfl⟩,he,hf⟩

end Lens
end
end SmalePugh.Proof
end

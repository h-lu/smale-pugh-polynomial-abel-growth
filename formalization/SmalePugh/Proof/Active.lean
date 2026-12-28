module

public import SmalePugh.Proof.Preparation
public import SmalePugh.Proof.Deflation
public import SmalePugh.Support.Compression
import Mathlib.Tactic.Linarith

/-!
# Centering the reciprocal equation

The transformed variable may itself vanish. All lower bounds concern
its difference from the centered primitive.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Compress
open Support Support.Planar Support.Compression
public section

variable {p : Pair} {r l u σ τ : ℝ} {v : ℝ → ℝ} {T : ℝ → ℝ} {I : ℝ × ℝ}

@[simp] theorem q_zero (p : Pair) : q p 0 = 0 := intervalIntegral.integral_same

@[simp] theorem q_one (p : Pair) : q p 1 = 0 := by
  rw [q,intervalIntegral.integral_sub (p.2.continuous.intervalIntegrable _ _)
      intervalIntegrable_const,intervalIntegral.integral_const,sub_zero,one_smul]
  exact sub_self _

theorem q_deriv (p : Pair) (t : ℝ) : HasDerivAt (q p) (p.2.eval t - meanB p) t := by
  have h := p.2.continuous.sub (continuous_const (y := meanB p))
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

theorem q_cont (p : Pair) : Continuous (q p) :=
  continuous_iff_continuousAt.mpr fun t => (q_deriv p t).continuousAt

theorem center (hv : Follows (reciprocal p) 0 1 r v) :
    Follows (active p) 0 1 r (fun t => v t + q p t) := by
  refine ⟨by simp [hv.1],hv.2.1.add (q_cont p).continuousOn,fun t ht => ?_⟩
  have h := (hv.2.2 t ht).add (q_deriv p t).hasDerivWithinAt
  convert h using 1
  rw [active,add_sub_cancel_right,reciprocal]
  ring

theorem small_factor {s t : ℝ} (h : (T s-s)*(T t-t) < 0) (σ : ℝ) :
    ∀ᶠ τ in 𝓝 0, (factor σ τ*T s-s)*(factor σ τ*T t-t) < 0 := by
  have hc : Continuous (fun τ => (factor σ τ*T s-s)*(factor σ τ*T t-t)) := by
    unfold factor
    fun_prop
  exact (hc.tendsto 0).eventually (gt_mem_nhds (by simpa [factor]))

theorem bounded_factor (hs : 0 < l ∨ u < 0)
    (ht : ScalarBracket (reciprocal p) (univ ×ˢ Ioo l u) I T) :
    ∀ᶠ τ in 𝓝 0, ∃ σ R, Factored p τ σ I R := by
  have hsign : ∃ σ ∈ signs, ∃ m : ℝ, 0 < m ∧ ∀ y ∈ Ioo l u, m ≤ σ*y := by
    rcases hs with h | h
    · exact ⟨1,by simp [signs],l,h,fun y hy => by simpa using hy.1.le⟩
    · exact ⟨-1,by simp [signs],-u,neg_pos.mpr h,fun y hy => by simpa using hy.2.le⟩
  obtain ⟨σ,hσ,m,hm,hg⟩ := hsign
  obtain ⟨⟨hab,hc,hn⟩,hx⟩ := ht
  have hT : ContinuousOn T (Icc I.1 I.2) := by
    simpa only [id_eq,sub_add_cancel] using hc.fun_add continuousOn_id
  filter_upwards [small_factor (T := T) hn σ] with τ hτ
  refine ⟨σ,T,hσ,⟨hab,(continuousOn_const.mul hT).sub continuousOn_id,hτ⟩,m,hm,?_⟩
  intro r hr
  obtain ⟨v,hv,he,hu⟩ := hx _ hr
  exact ⟨_,center hv,by simp [he],fun t ht => by simpa using hg (v t) (hu t ht).2⟩

theorem sign_sq (h : σ ∈ signs) : σ*σ = 1 := by
  rcases h with h | h <;> change σ = _ at h <;> rw [h] <;> ring

theorem sign_abs (h : σ ∈ signs) : |σ| = 1 := by
  rcases h with h | h <;> change σ = _ at h <;> simp [h]

theorem unit_sign (h : σ ∈ signs) {x : ℝ} (hx : 0 < σ*x) : |x| = σ*x := by
  rw [← abs_of_pos hx,abs_mul,sign_abs h,one_mul]

theorem factor_direction (h : σ ∈ signs) {μ : ℝ} (hm : τ * μ < 0) :
    0 < (factor σ τ - 1) * σ * μ := by
  rcases mul_neg_iff.mp hm with hm | hm <;> rcases h with h | h <;>
    change σ = _ at h <;> rw [h] <;> simp only [factor,neg_neg,one_mul,mul_one,mul_neg_one]
  · exact mul_pos_of_neg_of_neg (sub_neg.mpr (Real.exp_lt_one_iff.mpr (by linarith [hm.1]))) hm.2
  · exact mul_pos_of_neg_of_neg (neg_neg_of_pos (sub_pos.mpr
      (Real.one_lt_exp_iff.mpr (by linarith [hm.1])))) hm.2
  · exact mul_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith [hm.1]))) hm.2
  · exact mul_pos (neg_pos.mpr (sub_neg.mpr
      (Real.exp_lt_one_iff.mpr (by linarith [hm.1])))) hm.2

end
end SmalePugh.Proof.Compress
end

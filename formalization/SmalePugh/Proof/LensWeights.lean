module

public import SmalePugh.Proof.IntegralStability
public import Mathlib.Topology.Algebra.Polynomial
public import SmalePugh.Support.Lens
import Mathlib.Tactic.Linarith

/-!
# The fractional weights on the positive branch

Convergence takes place in the integral. At the endpoints the weights
are zero for every positive exponent.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
namespace SmalePugh.Proof.Lens
open Support Support.Lens Support.Planar
@[expose] public section

variable {α t l : ℝ}

theorem k_cont : Continuous k := by unfold k; fun_prop

theorem k_pos (ht : t ∈ Ioo (0:ℝ) 1) : 0 < k t := mul_pos ht.1 (sub_pos.mpr ht.2)
theorem k_nonneg (ht : t ∈ Icc (0:ℝ) 1) : 0 ≤ k t := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
theorem k_le (t : ℝ) : k t ≤ 1/4 := by unfold k; nlinarith [sq_nonneg (t-1/2)]

theorem weight_le (h : 0 ≤ α) (ht : t ∈ Icc (0:ℝ) 1) : k t ^ α ≤ 1 :=
  Real.rpow_le_one (k_nonneg ht) ((k_le t).trans (by norm_num)) h

theorem weight_cont (h : 0 ≤ α) : Continuous (fun t => k t ^ α) :=
  k_cont.rpow_const fun _ => Or.inr h

theorem weighted_limit {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun α : ℝ => ∫ t in (0:ℝ)..1, k t ^ α * f t) (𝓝[>] 0)
      (𝓝 (∫ t in (0:ℝ)..1, f t)) := by
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun t => |f t|)
    ?_ ?_ (hf.abs.intervalIntegrable _ _) ?_
  · filter_upwards [self_mem_nhdsWithin] with α hα
    exact ((weight_cont (show 0 < α from hα).le).mul hf).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with α hα
    apply Eventually.of_forall
    intro t ht
    rw [uIoc_of_le zero_le_one] at ht
    have ht' := Ioc_subset_Icc_self ht
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.rpow_nonneg (k_nonneg ht') _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (weight_le (show 0 < α from hα).le ht')
  · have hn : ∀ᵐ t : ℝ, t ≠ 1 := by
      rw [ae_iff]
      simp
    filter_upwards [hn] with t ht h
    rw [uIoc_of_le zero_le_one] at h
    have hp := k_pos ⟨h.1,lt_of_le_of_ne h.2 ht⟩
    have hc := (Real.continuousAt_const_rpow (b := 0) hp.ne').tendsto
    simpa only [Real.rpow_zero,one_mul] using (hc.mul_const (f t)).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))

theorem one_minus_limit {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun α : ℝ => ∫ t in (0:ℝ)..1, (1-k t ^ α) * f t) (𝓝[>] 0) (𝓝 0) := by
  have h := tendsto_const_nhds (x := ∫ t in (0:ℝ)..1, f t) |>.sub (weighted_limit hf)
  rw [sub_self] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with α hα
  have hc : Continuous (fun t => k t ^ α * f t) := (weight_cont (show 0 < α from hα).le).mul hf
  rw [← intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  exact intervalIntegral.integral_congr fun t _ => by simp [sub_mul]

def defect (p : Pair) (l α t : ℝ) :=
  (1-k t ^ α) * |p.2.eval t| + (1-k t ^ (2*α)) * (|p.1.eval t|/l)

theorem defect_cont (p : Pair) (l : ℝ) (h : 0 ≤ α) : Continuous (defect p l α) :=
  ((continuous_const.sub (weight_cont h)).mul p.2.continuous.abs).add
    ((continuous_const.sub (weight_cont (mul_nonneg two_pos.le h))).mul
      (p.1.continuous.abs.div_const _))

theorem defect_limit (p : Pair) (l : ℝ) :
    Tendsto (fun α : ℝ => ∫ t in (0:ℝ)..1, defect p l α t) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun α : ℝ => 2*α) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (show Continuous (fun x:ℝ => 2*x) by fun_prop).continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
    · exact (eventually_mem_set.mpr self_mem_nhdsWithin).mono fun _ h =>
        mul_pos two_pos (show 0 < _ from h)
  have h := (one_minus_limit p.2.continuous.abs).add
    ((one_minus_limit (p.1.continuous.abs.div_const l)).comp ht)
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with α hα
  have h' := (show 0 < α from hα).le
  exact (intervalIntegral.integral_add
    (((continuous_const.sub (weight_cont h')).mul p.2.continuous.abs).intervalIntegrable _ _)
    (((continuous_const.sub (weight_cont (mul_nonneg two_pos.le h'))).mul
      (p.1.continuous.abs.div_const l)).intervalIntegrable _ _)).symm

end
end SmalePugh.Proof.Lens
end

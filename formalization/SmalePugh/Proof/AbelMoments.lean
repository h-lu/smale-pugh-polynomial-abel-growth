module

public import SmalePugh.Proof.AreaForm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Tactic.Linarith

/-!
# Moments of a zero Abel transform

Integrating against a natural power of the level replaces the square
root kernel by a single beta integral. Its value is immaterial, only
strict positivity is needed.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
namespace SmalePugh.Proof.Lens.Moments
open Support Support.Lens
@[expose] public section

def kernel (j : ℕ) (y b : ℝ) := b^j * Real.sqrt (y-b)
def beta (j : ℕ) := ∫ t in (0:ℝ)..1, kernel j 1 t
def exponent (j : ℕ) := (j:ℝ)+3/2

@[fun_prop] theorem kernel_cont (j : ℕ) (y : ℝ) : Continuous (kernel j y) := by
  unfold kernel
  fun_prop

theorem beta_pos (j : ℕ) : 0 < beta j := by
  apply intervalIntegral.integral_pos zero_lt_one (kernel_cont j 1).continuousOn
  · intro t ht
    exact mul_nonneg (pow_nonneg ht.1.le _) (Real.sqrt_nonneg _)
  exact ⟨1/2,by norm_num,mul_pos (pow_pos (by norm_num) _) (Real.sqrt_pos.mpr (by norm_num))⟩

variable {α y m z : ℝ}

theorem scale_kernel (j : ℕ) (hy : 0 < y) (t : ℝ) :
    kernel j y (y*t) * y = y^(exponent j)*kernel j 1 t := by
  rw [kernel,kernel,← mul_one_sub,Real.sqrt_mul hy.le,mul_pow,
    show exponent j = (j:ℝ)+(1/2+1) by unfold exponent; ring,
    Real.rpow_add hy,Real.rpow_add hy,Real.rpow_natCast,Real.rpow_one,← Real.sqrt_eq_rpow]
  ring

theorem int_kernel (j : ℕ) (hy : 0 < y) (hm : y ≤ m) :
    (∫ b in Ioo 0 m, kernel j y b) = y^(exponent j) * beta j := by
  have hc := kernel_cont j y
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le (hy.le.trans hm),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 y) (hc.intervalIntegrable y m)]
  have hz : (∫ b in y..m, kernel j y b) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => 0),intervalIntegral.integral_zero]
    rw [uIcc_of_le hm]
    intro b hb
    simp only [kernel,Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr hb.1),mul_zero]
  rw [hz,add_zero,beta,← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_congr (f := fun t => y^exponent j*kernel j 1 t)
      (g := fun t => kernel j y (y*t)*y) (fun t _ => (scale_kernel j hy t).symm),
    intervalIntegral.integral_mul_const,intervalIntegral.integral_comp_mul_left (kernel j y) hy.ne',
    mul_zero,mul_one,smul_eq_mul]
  field_simp

def input (α : ℝ) (F : Polynomial ℝ) (z : ℝ) := z^(α/2-1) * F.eval z
def joint (α : ℝ) (F : Polynomial ℝ) (j : ℕ) (b z : ℝ) :=
  kernel j (profile α z) b * input α F z

variable {F : Polynomial ℝ}

theorem joint_int (hα : 0 < α) (F : Polynomial ℝ) (j : ℕ) :
    Integrable (Function.uncurry (joint α F j))
      ((volume.restrict (Ioo 0 (peak α))).prod (volume.restrict (Ioo (0:ℝ) (1/4)))) := by
  let I := Icc 0 (peak α)
  let J := Icc (0:ℝ) (1/4)
  have ht : IntegrableOn (fun b : ℝ => b^j) I := (continuous_id'.pow j).integrableOn_Icc
  have hz : IntegrableOn (fun z : ℝ => z^(α/2-1)) J := by
    apply (integrableOn_Icc_iff_integrableOn_Ioc).mpr
    exact (intervalIntegral.intervalIntegrable_rpow' (by linarith)).1
  have hf := hz.mul_continuousOn F.continuous.continuousOn isCompact_Icc
  let U (x : ℝ × ℝ) := x.1^j*input α F x.2
  have hU : IntegrableOn U (I ×ˢ J) (volume.prod volume) := by
    unfold IntegrableOn
    rw [← Measure.prod_restrict]
    exact Integrable.mul_prod ht hf
  have hc : Continuous (fun x : ℝ × ℝ => Real.sqrt (profile α x.2-x.1)) :=
    (((profile_cont hα).comp continuous_snd).sub continuous_fst).sqrt
  have he : Function.uncurry (joint α F j) = fun x => U x * Real.sqrt (profile α x.2-x.1) := by
    funext x
    simp only [Function.uncurry,joint,kernel,U]
    ring
  rw [Measure.prod_restrict,he]
  exact (hU.mul_continuousOn hc.continuousOn (isCompact_Icc.prod isCompact_Icc)).mono_set
    (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)

theorem joint_zero (α b : ℝ) (j : ℕ) (h : areaTransform α F b = 0) :
    (∫ z in Ioo (0:ℝ) (1/4), joint α F j b z) = 0 := by
  have he : joint α F j b = fun z => b^j*
      (Real.sqrt (max (z^α*(1/4-z)-b) 0)*z^(α/2-1)*F.eval z) := by
    funext z
    rw [joint,kernel,input,sqrt_positive_part,profile]
    ring
  rw [areaTransform] at h
  rw [he,← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num),intervalIntegral.integral_const_mul,
    (mul_eq_zero.mp h).resolve_left (by norm_num),mul_zero]

theorem vanishing (hα : 0 < α)
    (h : ∀ b ∈ Ioo 0 (peak α), areaTransform α F b = 0) (j : ℕ) :
    (∫ z in Ioo (0:ℝ) (1/4), profile α z^(exponent j)*input α F z) = 0 := by
  have he : (∫ b in Ioo 0 (peak α), ∫ z in Ioo (0:ℝ) (1/4), joint α F j b z) = 0 := by
    rw [setIntegral_congr_fun measurableSet_Ioo (g := fun _ => 0)
      (fun b hb => joint_zero α b j (h b hb)),integral_zero]
  rw [integral_integral_swap (joint_int hα F j)] at he
  apply mul_left_cancel₀ (beta_pos j).ne'
  rw [mul_zero,← integral_const_mul]
  refine Eq.trans ?_ he
  apply setIntegral_congr_fun measurableSet_Ioo
  intro z hz
  have hp : 0 < profile α z := mul_pos (Real.rpow_pos_of_pos hz.1 _) (sub_pos.mpr hz.2)
  simp only [joint]
  rw [integral_mul_const,int_kernel _ hp (profile_le hα hz.1.le)]
  ring

end
end SmalePugh.Proof.Lens.Moments
end

module

public import SmalePugh.Proof.OvalVariation
import Mathlib.Tactic.FieldSimp

/-!
# The Abel integral in horizontal coordinates
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
namespace SmalePugh.Proof.Lens
open Support Support.Lens
@[expose] public section

variable {α b z : ℝ}

def slice (α b : ℝ) (F : Polynomial ℝ) (z : ℝ) :=
  2 * width α b z * z^(α-1) * F.eval z

theorem slice_cont (α b : ℝ) (F : Polynomial ℝ) (hz : 0 < z) :
    ContinuousAt (slice α b F) z :=
  ((continuousAt_const.mul (width_cont α b hz)).mul
    (continuousAt_id.rpow_const (Or.inl hz.ne'))).mul F.continuous.continuousAt

theorem slice_int (hα : 0 < α) (hb : b ∈ Ioo 0 (peak α)) (F : Polynomial ℝ) :
    IntervalIntegrable (slice α b F) volume (bottom α b) (top α b) :=
  ContinuousOn.intervalIntegrable fun _ hz =>
    (slice_cont α b F (bottom_pos hα hb hz)).continuousWithinAt

theorem sqrt_positive_part (x : ℝ) : Real.sqrt (max x 0) = Real.sqrt x := by
  rcases le_total x 0 with h | h
  · rw [max_eq_right h,Real.sqrt_zero,Real.sqrt_eq_zero_of_nonpos h]
  rw [max_eq_left h]

theorem slice_eq (F : Polynomial ℝ) (b α : ℝ) (hz : 0 < z) :
    2*(Real.sqrt (max (profile α z-b) 0) * z^(α/2-1)*F.eval z) = slice α b F z := by
  have hp := Real.rpow_pos_of_pos hz α
  have hs : Real.sqrt (z^α) = z^(α/2) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hz.le]
    rw [mul_one_div]
  have he : profile α z - b = z^α*(1/4-z-b/z^α) := by
    rw [profile,mul_sub _ (1/4-z),mul_div_cancel₀ _ hp.ne']
  rw [sqrt_positive_part,he,Real.sqrt_mul hp.le,hs,slice,width,
    show α-1 = α/2+(α/2-1) by ring,Real.rpow_add hz]
  ring

theorem area_eq (hα : 0 < α) (hb : b ∈ Ioo 0 (peak α)) (F : Polynomial ℝ) :
    areaTransform α F b = ∫ z in bottom α b..top α b, slice α b F z := by
  let J := Ioo (bottom α b) (top α b)
  have hs : J ⊆ Ioc (0:ℝ) (1/4) := fun _ h =>
    ⟨(bottom_spec hα hb).1.1.trans h.1,(h.2.trans (top_spec hα hb).1.2).le⟩
  rw [areaTransform,← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le (by norm_num),
    intervalIntegral.integral_of_le (bottom_lt hα hb).le,integral_Ioc_eq_integral_Ioo (x := bottom α b)]
  have he : (∫ z in Ioc (0:ℝ) (1/4), J.indicator (slice α b F) z) =
      ∫ z in J, slice α b F z := by
    rw [setIntegral_indicator (show MeasurableSet J from measurableSet_Ioo),
      inter_eq_right.mpr hs]
  refine Eq.trans ?_ he
  apply setIntegral_congr_fun measurableSet_Ioc
  intro z hz
  refine (slice_eq F b α hz.1).trans ?_
  by_cases h : z ∈ J
  · rw [indicator_of_mem h]
  rw [indicator_of_notMem h,slice,width_zero hz.1 (le_of_not_gt
    (fun hh => h ((profile_gt hα hb hz.1.le).mp hh)))]
  ring

theorem area_sum {ι : Type} (hα : 0 < α) (hb : b ∈ Ioo 0 (peak α))
    (s : Finset ι) (a : ι → ℝ) (F : ι → Polynomial ℝ) :
    areaTransform α (∑ i ∈ s, Polynomial.C (a i)*F i) b =
      ∑ i ∈ s, a i * areaTransform α (F i) b := by
  simp only [area_eq hα hb,← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_finsetSum (f := fun i z => a i*slice α b (F i) z)
    (fun i _ => (slice_int hα hb _).const_mul _)]
  apply intervalIntegral.integral_congr
  intro z _
  simp only [slice,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

end
end SmalePugh.Proof.Lens
end

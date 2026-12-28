module

public import SmalePugh.Proof.AbelMoments
import Mathlib.Tactic.Linarith

/-!
# An elementary beta recurrence for the selected level moments

Select level powers j = l(n+2)-2. The exponent of z is then the
integer n+1. Integration by parts gives a recurrence with linear
factors in n+2 and half-integral shifts.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
namespace SmalePugh.Proof.Lens.Moments
open Support Support.Lens
@[expose] public section

def index (l n : ℕ) := l*(n+2)-2
def sample (n : ℕ) := (n:ℝ)+2
def weight (l n i : ℕ) (z : ℝ) := z^(n+1+i)*(1/4-z)^exponent (index l n)
def M (l n i : ℕ) := ∫ z in (0:ℝ)..(1/4), weight l n i z
def up (i : ℕ) (x : ℝ) := x+i
def down (l i : ℕ) (x : ℝ) := 4*(((l:ℝ)+1)*x+i+1/2)

variable {l n i : ℕ} {z : ℝ} {F : Polynomial ℝ}

theorem exponent_pos (j : ℕ) : 0 < exponent j := by unfold exponent; positivity

theorem index_cast (hl : 1 ≤ l) (n : ℕ) : (index l n : ℝ) = (l:ℝ)*sample n-2 := by
  have h := Nat.mul_le_mul_right (n+2) hl
  rw [index,Nat.cast_sub (by omega)]
  simp [sample]

theorem pow_index (hl : 1 ≤ l) (n : ℕ) {z : ℝ} (hz : z ∈ Ioo (0:ℝ) (1/4)) :
    profile (l:ℝ)⁻¹ z ^ exponent (index l n) * input (l:ℝ)⁻¹ F z =
      weight l n 0 z * F.eval z := by
  have hp : (l:ℝ) ≠ 0 := by exact_mod_cast (show l ≠ 0 by omega)
  have he : (l:ℝ)⁻¹ * exponent (index l n) + ((l:ℝ)⁻¹/2-1) = ↑(n+1) := by
    rw [exponent,index_cast hl,Nat.cast_add,Nat.cast_one,sample]
    field_simp
    ring
  rw [profile,Real.mul_rpow (Real.rpow_nonneg hz.1.le _) (sub_nonneg.mpr hz.2.le),
    ← Real.rpow_mul hz.1.le,input,weight,Nat.add_zero,← Real.rpow_natCast z (n+1),← he,
    Real.rpow_add hz.1]
  ring

@[fun_prop] theorem weight_cont (l n i : ℕ) : Continuous (weight l n i) :=
  (continuous_id'.pow _).mul ((continuous_const.sub continuous_id').rpow_const
    fun _ => Or.inr (exponent_pos _).le)

theorem M_pos (l n i : ℕ) : 0 < M l n i := by
  apply intervalIntegral.integral_pos (by norm_num) (weight_cont _ _ _).continuousOn
  · intro t ht
    exact mul_nonneg (pow_nonneg ht.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr ht.2) _)
  exact ⟨1/8,by norm_num,mul_pos (pow_pos (by norm_num) _)
    (Real.rpow_pos_of_pos (by norm_num) _)⟩

theorem vanishing_sum (hl : 1 ≤ l)
    (h : ∀ b ∈ Ioo 0 (peak (l:ℝ)⁻¹), areaTransform (l:ℝ)⁻¹ F b = 0) (n : ℕ) :
    ∑ i ∈ Finset.range (F.natDegree+1), F.coeff i*M l n i = 0 := by
  have hα : 0 < (l:ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast hl)
  refine Eq.trans ?_ (vanishing hα h (index l n))
  unfold M
  simp_rw [← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_finsetSum (f := fun i z => F.coeff i*weight l n i z)
      (fun i _ => ((weight_cont l n i).intervalIntegrable _ _).const_mul _),
    intervalIntegral.integral_of_le (by norm_num),integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro z hz
  simp only [pow_index (F := F) hl n hz,Polynomial.eval_eq_sum_range,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp only [weight,Nat.add_zero,pow_add]; ring

theorem recurrence (hl : 1 ≤ l) (n i : ℕ) :
    down l i (sample n)*M l n (i+1) = up i (sample n)*M l n i := by
  let a := n+1+i
  let γ := exponent (index l n)
  let P := fun z : ℝ => 4*(z^(a+1)*(1/4-z)^(γ+1))
  let D := fun z : ℝ => up i (sample n)*weight l n i z -
    down l i (sample n)*weight l n (i+1) z
  have hγ : 0 < γ := exponent_pos _
  have hc : Continuous P := continuous_const.mul ((continuous_id'.pow _).mul
    ((continuous_const.sub continuous_id').rpow_const fun _ => Or.inr (by positivity)))
  have hD : IntervalIntegrable D volume 0 (1/4) :=
    (((weight_cont _ _ _).intervalIntegrable _ _).const_mul _).sub
      (((weight_cont _ _ _).intervalIntegrable _ _).const_mul _)
  have h' (z) (hz : z ∈ Ioo (0:ℝ) (1/4)) : HasDerivAt P (D z) z := by
    have hp := (sub_pos.mpr hz.2).ne'
    convert (((hasDerivAt_id' z).pow (a+1)).mul
      (((hasDerivAt_id' z).const_sub (1/4)).rpow_const (p := γ+1)
        (Or.inl hp))).const_mul 4 using 1
    simp only [D,weight,Pi.pow_apply,Nat.add_sub_cancel,
      show n+1+(i+1) = a+1 by omega,show n+1+i = a by rfl,
      add_sub_cancel_right,Real.rpow_add_one hp,pow_succ]
    have h₁ : up i (sample n) = (a:ℝ)+1 := by simp only [up,sample,a,Nat.cast_add,Nat.cast_one]; ring
    have h₂ : down l i (sample n) = 4*((a:ℝ)+1+γ+1) := by
      simp only [down,sample,a,γ,exponent,index_cast hl,Nat.cast_add,Nat.cast_one]
      ring
    rw [h₁,h₂,Nat.cast_succ a]
    unfold γ
    ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) hc.continuousOn h' hD
  have h₀ : P 0 = 0 := by simp [P]
  have h₁ : P (1/4) = 0 := by
    simp only [P,sub_self,Real.zero_rpow (show γ+1 ≠ 0 by positivity),mul_zero]
  rw [h₀,h₁,sub_zero] at he
  unfold D at he
  rw [intervalIntegral.integral_sub
      (((weight_cont _ _ _).intervalIntegrable _ _).const_mul _)
      (((weight_cont _ _ _).intervalIntegrable _ _).const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at he
  exact (sub_eq_zero.mp he).symm

end
end SmalePugh.Proof.Lens.Moments
end

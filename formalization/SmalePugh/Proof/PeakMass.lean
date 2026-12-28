module

public import SmalePugh.Proof.SiteControl
public import SmalePugh.Proof.DegreeProfiles
import Mathlib.Tactic.Linarith

/-!
# Signed mass concentrated on one side of each prescribed cut
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Nodes
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Gaps Polynomial Real

def mass (g H : Polynomial ℝ) (b : ℝ) := ∫ t in (0:ℝ)..b, g.eval t * H.eval t

theorem mass_add (g H P : Polynomial ℝ) (b : ℝ) :
    mass g (H+P) b = mass g H b + mass g P b := by
  simp only [mass,eval_add,mul_add]
  exact intervalIntegral.integral_add
    ((g.continuous.mul H.continuous).intervalIntegrable _ _)
    ((g.continuous.mul P.continuous).intervalIntegrable _ _)

theorem mass_scale (g H : Polynomial ℝ) (a b : ℝ) :
    mass g (C a * H) b = a * mass g H b := by
  simp only [mass,eval_mul,eval_C,mul_left_comm (g.eval _) a,intervalIntegral.integral_const_mul]

theorem mass_deriv (g H : Polynomial ℝ) (b : ℝ) :
    HasDerivAt (mass g H) (g.eval b * H.eval b) b :=
  intervalIntegral.integral_hasDerivAt_right ((g.continuous.mul H.continuous).intervalIntegrable _ _)
    (g.continuous.mul H.continuous).stronglyMeasurable.stronglyMeasurableAtFilter
    (g.continuous.mul H.continuous).continuousAt

theorem peak_ineq {w t : ℝ} (ht : 0 ≤ t) (hs : 1 < t → 0 < w) (n : ℕ) :
    (n:ℝ) * (max w 0 * max (t-1) 0) - |w| ≤ w * t^n := by
  rcases lt_or_ge 1 t with h|h
  · have hp := hs h
    rw [max_eq_left hp.le,max_eq_left (sub_nonneg.mpr h.le),abs_of_pos hp]
    have he := one_add_mul_le_pow (by linarith : -2 ≤ t-1) n
    rw [add_sub_cancel] at he
    linarith [mul_le_mul_of_nonneg_left he hp.le]
  rw [max_eq_right (sub_nonpos.mpr h),mul_zero,mul_zero,zero_sub]
  exact le_trans (neg_le_neg (show |w*t^n| ≤ |w| by
    rw [abs_mul,abs_of_nonneg (pow_nonneg ht _)]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ ht h))) (neg_abs_le _)

variable {a y : ℝ} {g P : Polynomial ℝ}

structure Focus (g P : Polynomial ℝ) (a y : ℝ) : Prop where
  inside : y ∈ Ioo (0:ℝ) 1
  peak : 1 < P.eval y
  nn : ∀ t ∈ unitSeg, 0 ≤ P.eval t
  sign : ∀ t ∈ unitSeg, 1 < P.eval t → 0 < a*g.eval t

theorem Focus.diverges (h : Focus g P a y) :
    Tendsto (fun n : ℕ => a * mass g (P^n) 1) atTop atTop := by
  let w := fun t => a * g.eval t
  let b := fun t => max (w t) 0 * max (P.eval t-1) 0
  have hw : Continuous w := continuous_const.mul g.continuous
  have hb : Continuous b := by unfold b; fun_prop
  have hy := Ioo_subset_Icc_self h.inside
  have hp : 0 < ∫ t in (0:ℝ)..1, b t := by
    refine intervalIntegral.integral_pos zero_lt_one hb.continuousOn
      (fun _ _ => mul_nonneg (le_max_right _ _) (le_max_right _ _)) ⟨y,hy,?_⟩
    exact mul_pos (lt_max_of_lt_left (h.sign _ hy h.peak))
      (lt_max_of_lt_left (sub_pos.mpr h.peak))
  let M := ∫ t in (0:ℝ)..1, |w t|
  have ht : Tendsto (fun n : ℕ => (n:ℝ) * (∫ t in (0:ℝ)..1, b t) - M) atTop atTop :=
    (tendsto_atTop_add_const_right _ (-M) (tendsto_natCast_atTop_atTop.atTop_mul_const hp))
  apply tendsto_atTop_mono' atTop _ ht
  refine Eventually.of_forall fun n => ?_
  have hh := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
    (((continuous_const (y := (n:ℝ))).mul hb).sub hw.abs |>.intervalIntegrable 0 1)
    ((hw.mul (P.continuous.pow n)).intervalIntegrable _ _)
    (fun t ht => peak_ineq (h.nn t ht) (h.sign t ht) n)
  simp only [Pi.sub_apply,Pi.mul_apply,Pi.pow_apply] at hh
  rw [intervalIntegral.integral_sub (f := fun t => (n:ℝ)*b t) (((continuous_const (y := (n:ℝ))).mul hb).intervalIntegrable _ _)
    (hw.abs.intervalIntegrable _ _),intervalIntegral.integral_const_mul] at hh
  simpa only [w,M,mass,mul_assoc,eval_pow,intervalIntegral.integral_const_mul] using hh


def amount (a : ℝ) (g P : Polynomial ℝ) (n : ℕ) := a / mass g (P^n) 1

def concentrated (a : ℝ) (g P : Polynomial ℝ) (n : ℕ) := C (amount a g P n) * P^n

theorem Focus.event (h : Focus g P a y) :
    ∀ᶠ n in atTop, 0 < amount a g P n ∧ mass g (concentrated a g P n) 1 = a := by
  filter_upwards [h.diverges.eventually (eventually_gt_atTop 0)] with n hn
  have he := right_ne_zero_of_mul hn.ne'
  unfold concentrated amount
  rw [mass_scale,div_mul_cancel₀ _ he]
  refine ⟨?_,rfl⟩
  rcases mul_pos_iff.mp hn with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact div_pos h₁ h₂
  exact div_pos_of_neg_of_neg h₁ h₂

theorem Focus.amount_limit (h : Focus g P a y) : Tendsto (amount a g P) atTop (𝓝 0) := by
  have he := left_ne_zero_of_mul (h.sign y (Ioo_subset_Icc_self h.inside) h.peak).ne'
  refine (tendsto_const_nhds (x := a*a) |>.div_atTop h.diverges).congr ?_
  intro n
  rw [amount,mul_div_mul_left _ _ he]

theorem Focus.outside (h : Focus g P a y) {b c : ℝ} (hb : b ∈ unitSeg) (hc : c ∈ unitSeg)
    (hl : ∀ t ∈ uIcc b c, P.eval t ≤ 1) : Tendsto
      (fun n => ∫ t in b..c, g.eval t * (concentrated a g P n).eval t) atTop (𝓝 0) := by
  obtain ⟨M,hM⟩ := isCompact_uIcc.exists_bound_of_continuousOn
    (g.continuous.continuousOn (s := uIcc b c))
  have hu := (h.amount_limit.abs.const_mul M).mul_const |c-b|
  rw [abs_zero,mul_zero,zero_mul] at hu
  apply squeeze_zero_norm' _ hu
  refine Eventually.of_forall fun n => intervalIntegral.norm_integral_le_of_norm_le_const ?_
  intro t ht
  have hx := uIoc_subset_uIcc ht
  simp only [concentrated,eval_mul,eval_C,eval_pow,norm_mul,Real.norm_eq_abs]
  exact mul_le_mul (hM _ hx) (mul_le_of_le_one_right (abs_nonneg _)
    (by rw [abs_of_nonneg (pow_nonneg (h.nn _ (uIcc_subset_Icc hb hc hx)) _)]
        exact pow_le_one₀ (h.nn _ (uIcc_subset_Icc hb hc hx)) (hl _ hx)))
    (by positivity) ((norm_nonneg _).trans (hM _ hx))

theorem Focus.cut (h : Focus g P a y) {x : ℝ} (hx : x ∈ unitSeg)
    (hl : ∀ t ∈ unitSeg, 1 < P.eval t → (x-t)*(x-y) > 0) :
    Tendsto (fun n => mass g (concentrated a g P n) x) atTop
      (𝓝 (if y < x then a else 0)) := by
  by_cases hy : y < x
  · rw [ite_eq_left hy]
    have ht : ∀ t ∈ uIcc x 1, P.eval t ≤ 1 := by
      intro t ht
      rw [uIcc_of_le hx.2] at ht
      exact le_of_not_gt fun he => (hl t ⟨hx.1.trans ht.1,ht.2⟩ he).not_ge
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht.1) (sub_nonneg.mpr hy.le))
    have hu := (h.outside hx (right_mem_Icc.mpr zero_le_one) ht).const_sub a
    rw [sub_zero] at hu
    refine hu.congr' (h.event.mono fun n hn => ?_)
    have hc := g.continuous.mul (concentrated a g P n).continuous
    have hw := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 x (μ := MeasureTheory.volume)) (hc.intervalIntegrable x 1)
    exact sub_eq_iff_eq_add.mpr ((hw.trans hn.2).symm)
  rw [ite_eq_right hy]
  apply h.outside (left_mem_Icc.mpr zero_le_one) hx
  intro t ht
  rw [uIcc_of_le hx.1] at ht
  exact le_of_not_gt fun he => (hl t ⟨ht.1,ht.2.trans hx.2⟩ he).not_ge
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) (sub_nonpos.mpr (le_of_not_gt hy)))


end
end SmalePugh.Proof.Nodes
end

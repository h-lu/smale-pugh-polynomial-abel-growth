module

public import SmalePugh.Proof.CompactPeriods
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import SmalePugh.Proof.CompactExact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Derivation of the regular singular system by an exact differential
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.PF
open SmalePugh.Support
@[expose] public section

open Bern


open Cubic

def boundaryTerm (i : Idx) (x t : ℝ) := head i x t / Real.sqrt (rad x t)
def contracted (i : Idx) (x t : ℝ) :=
  A x i 0 * kernel 0 x t + A x i 1 * kernel 1 x t + A x i 2 * kernel 2 x t

theorem boundaryTerm_diff (i : Idx) {x t : ℝ} (hx : x ∈ spanX) (ht : t ∈ seg) :
    HasDerivAt (boundaryTerm i x)
      (x*p x*kernel₁ i x t - contracted i x t) t := by
  have hd : HasDerivAt (rad x) (x*(2-x)*W.derivative.eval t/2) t :=
    (((W.hasDerivAt t).const_mul (x*(2-x))).div_const 2).const_add _
  have hp := rad_pos hx ht
  have hn := (Real.sqrt_pos.mpr hp).ne'
  have hs := Real.sq_sqrt hp.le
  have h := differential_identity i hx.2 t
  rw [← hs] at h
  have hc : contracted i x t = combine x i t / Real.sqrt (rad x t) := by
    simp only [contracted,combine,kernel,Fin.val_zero,Fin.val_one,show (2:Idx).val = 2 by rfl,
      pow_one,pow_zero]
    ring
  convert (head_deriv i x t).div (hd.sqrt hp.ne') hn using 1
  · rfl
  rw [hc,kernel₁]
  field_simp
  linarith only [h]

theorem boundaryTerm_ends (i : Idx) {x : ℝ} (hx : x < 1) :
    boundaryTerm i x 1 - boundaryTerm i x (-1) = b x i := by
  have hz := sub_pos.mpr hx
  have h₁ : Real.sqrt (rad x 1) = 1-x := by simp [rad,W_eval,Real.sqrt_sq hz.le]
  have h₂ : Real.sqrt (rad x (-1)) = 1-x := by
    rw [rad,W_eval,show (-1:ℝ)^2 = 1 by norm_num]
    simp [Real.sqrt_sq hz.le]
  rw [boundaryTerm,boundaryTerm,h₁,h₂,← sub_div,head_ends _ hx,mul_div_cancel_left₀ _ hz.ne']

theorem contraction (i : Idx) {x : ℝ} (hx : x ∈ spanX) :
    IntervalIntegrable (contracted i x) MeasureTheory.volume (-1) 1 ∧
    (∫ t in (-1:ℝ)..1, contracted i x t) = dot (A x i) (periods x) := by
  have h (j : Idx) := (kernel_int j hx).const_mul (A x i j)
  refine ⟨((h 0).add (h 1)).add (h 2),?_⟩
  unfold contracted
  rw [intervalIntegral.integral_add ((h 0).add (h 1)) (h 2),
    intervalIntegral.integral_add (h 0) (h 1)]
  simp only [dot,periods,intervalIntegral.integral_const_mul]

theorem periods_equation : Equation periods := by
  refine ⟨fun i _ hx => (periods_deriv (in_span hx) i).continuousAt.continuousWithinAt,
    periods_start,fun x hx i => (periods_deriv (in_span (Ioo_subset_Ico_self hx)) i).differentiableAt.hasDerivAt,
    ?_⟩
  intro x hx i
  have hy := in_span (Ioo_subset_Ico_self hx)
  have hk : IntervalIntegrable (kernel₁ i x) MeasureTheory.volume (-1) 1 := by
    have hh : ContinuousOn (kernel₁ i x) seg :=
      (kernel₁_cont i).comp (continuous_const.prodMk continuous_id').continuousOn
        (fun _ h => ⟨hy,h⟩)
    unfold seg at hh
    rw [← uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hh
    exact hh.intervalIntegrable
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => boundaryTerm_diff i hy (t := t) ((uIcc_of_le
      (by norm_num : (-1:ℝ) ≤ 1)).subset ht))
    ((hk.const_mul (x*p x)).sub (contraction i hy).1)
  rw [intervalIntegral.integral_sub (hk.const_mul _) (contraction i hy).1,intervalIntegral.integral_const_mul,
    (contraction i hy).2,boundaryTerm_ends i hx.2] at h
  rw [slope,(periods_deriv hy i).deriv]
  exact sub_eq_iff_eq_add'.mp h

end
end SmalePugh.Proof.PF
end

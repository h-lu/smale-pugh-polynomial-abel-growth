module

public import SmalePugh.Proof.CompactIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.FieldSimp

/-!
# The scaled integral vector and its initial and derivative data
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.PF
open SmalePugh.Support
@[expose] public section

open Bern


open Cubic

def kernel (i : Idx) (x t : ℝ) := t^i.val / Real.sqrt (rad x t)
def kernel₁ (i : Idx) (x t : ℝ) :=
  (1-x)*(1-W.eval t/2)*t^i.val / Real.sqrt (rad x t)^3
def periods (x : ℝ) (i : Idx) := ∫ t in (-1:ℝ)..1, kernel i x t

abbrev spanX := Ioo (-1/100:ℝ) 1
theorem in_span {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) : x ∈ spanX :=
  ⟨lt_of_lt_of_le (by norm_num) hx.1,hx.2⟩

theorem rad_cont : Continuous (fun z : ℝ × ℝ => rad z.1 z.2) := by
  unfold rad
  have hw := W.continuous.comp (continuous_snd (X := ℝ))
  exact ((continuous_const.sub continuous_fst).pow 2).add
    (((continuous_fst.mul (continuous_const.sub continuous_fst)).mul hw).div_const _)

theorem kernel_cont (i : Idx) : ContinuousOn
    (fun z : ℝ × ℝ => kernel i z.1 z.2) (spanX ×ˢ seg) :=
  (continuous_snd.pow _).continuousOn.div rad_cont.sqrt.continuousOn (fun _ h =>
    (Real.sqrt_pos.mpr (rad_pos h.1 h.2)).ne')

theorem kernel₁_cont (i : Idx) : ContinuousOn
    (fun z : ℝ × ℝ => kernel₁ i z.1 z.2) (spanX ×ˢ seg) :=
  (((continuous_const.sub continuous_fst).mul
    (continuous_const.sub ((W.continuous.comp continuous_snd).div_const _))).mul
      (continuous_snd.pow _)).continuousOn.div (rad_cont.sqrt.pow _).continuousOn
    (fun _ h => pow_ne_zero _ (Real.sqrt_pos.mpr (rad_pos h.1 h.2)).ne')

theorem kernel_deriv (i : Idx) {x t : ℝ} (hx : x ∈ spanX) (ht : t ∈ seg) :
    HasDerivAt (fun z => kernel i z t) (kernel₁ i x t) x := by
  have h := hasDerivAt_id' x
  have hd : HasDerivAt (fun z => rad z t) (-2*(1-x)*(1-W.eval t/2)) x := by
    convert ((h.const_sub 1).fun_pow 2).add
      (((h.mul (h.const_sub 2)).mul_const (W.eval t)).div_const 2) using 1
    · rfl
    norm_num; ring
  have hp := rad_pos hx ht
  have hn := (Real.sqrt_pos.mpr hp).ne'
  convert (hasDerivAt_const x (t^i.val)).div (hd.sqrt hp.ne') hn using 1
  · rfl
  unfold kernel₁
  field_simp
  ring

theorem kernel_int (i : Idx) {x : ℝ} (hx : x ∈ spanX) :
    IntervalIntegrable (kernel i x) MeasureTheory.volume (-1) 1 := by
  have ht : uIcc (-1:ℝ) 1 = seg := uIcc_of_le (by norm_num)
  exact ((kernel_cont i).comp (f := fun t => (x,t))
    (continuous_const.prodMk continuous_id').continuousOn
    (fun _ h => ⟨hx,ht ▸ h⟩)).intervalIntegrable

theorem periods_deriv {x : ℝ} (hx : x ∈ spanX) (i : Idx) :
    HasDerivAt (fun z => periods z i) (∫ t in (-1:ℝ)..1, kernel₁ i x t) x :=
  fixed_derivative isOpen_Ioo hx (kernel_cont i) (kernel₁_cont i)
    (fun _ hy _ ht => kernel_deriv _ hy ht)

theorem periods_start (i : Idx) : periods 0 i = origin i := by
  have he : kernel i 0 = fun t => t^i.val := by ext; simp [kernel,rad]
  rw [periods,he,integral_pow]
  fin_cases i <;> norm_num [origin]


end
end SmalePugh.Proof.PF
end

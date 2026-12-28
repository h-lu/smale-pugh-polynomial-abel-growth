module

public import SmalePugh.Proof.RadicalIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Identities valid along every nonzero closed trajectory
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Cub
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Polynomial

abbrev segment := uIcc (-1:ℝ) 1
theorem segment_eq : segment = Icc (-1) 1 := uIcc_of_le (by norm_num)

variable {p : Pair} {r : ℝ}

theorem rec_sign (hr : r ∈ closed p (-1)) (hn : r ≠ 0) {t : ℝ} (ht : t ∈ segment) :
    0 < r * reciprocal p r t := by
  have hh := solves_sign (path_solves hr.1) hn ht
  rw [reciprocal,← div_eq_mul_inv]
  exact div_pos_iff.mpr (mul_pos_iff.mp hh)

theorem rec_ne (hr : r ∈ closed p (-1)) (hn : r ≠ 0) {t : ℝ} (ht : t ∈ segment) :
    reciprocal p r t ≠ 0 := right_ne_zero_of_mul (rec_sign hr hn ht).ne'

theorem rec_cont (hr : r ∈ closed p (-1)) (hn : r ≠ 0) :
    ContinuousOn (reciprocal p r) segment :=
  (path_solves hr.1).2.1.inv₀ (fun _ ht =>
    right_ne_zero_of_mul (solves_sign (path_solves hr.1) hn ht).ne')

theorem rec_start (hr : r ∈ closed p (-1)) : reciprocal p r (-1) = r⁻¹ :=
  congrArg Inv.inv (path_solves hr.1).1
theorem rec_end (hr : r ∈ closed p (-1)) : reciprocal p r 1 = r⁻¹ := congrArg Inv.inv hr.2

theorem rec_deriv (hr : r ∈ closed p (-1)) (hn : r ≠ 0) {t : ℝ} (ht : t ∈ segment) :
    HasDerivWithinAt (reciprocal p r) (-(p.1.eval t/(reciprocal p r t) + p.2.eval t)) segment t := by
  have hx := right_ne_zero_of_mul (solves_sign (path_solves hr.1) hn ht).ne'
  convert ((path_solves hr.1).2.2 t ht).inv hx using 1
  · rfl
  simp only [velocity,reciprocal,show ∀ s : ℝ, algebraMap ℝ ℝ s = s from fun _ => rfl]
  field_simp

def recPrimitive (u y : ℝ) : ℝ :=
  if u = 0 then y^2/2 else (u*y-Real.log (1+u*y))/u^2

theorem rec_primitive {u y : ℝ} (h : 1+u*y ≠ 0) :
    HasDerivAt (recPrimitive u) (y/(1+u*y)) y := by
  by_cases hu : u = 0
  · subst u
    simp only [show recPrimitive 0 = fun s => s^2/2 by funext s; simp [recPrimitive]]
    convert ((hasDerivAt_id' y).fun_pow 2).div_const 2 using 1
    ring
  have hd := (hasDerivAt_id' y).const_mul u
  rw [show recPrimitive u = fun s => (u*s-Real.log (1+u*s))/u^2 by
    funext s; simp [recPrimitive,hu]]
  convert (hd.fun_sub ((hd.const_add 1).log h)).div_const (u^2) using 1
  simp only [mul_one]
  apply (div_eq_div_iff h (pow_ne_zero 2 hu)).mpr
  simp only [div_eq_mul_inv]
  linear_combination u*(mul_inv_cancel₀ h)

theorem integrated : Integrated := by
  intro p r u hr hn hu
  let y := reciprocal p r
  let F := fun t => -recPrimitive u (y t)
  let G := fun t => (p.2.eval t-u*p.1.eval t)*y t/(1+u*y t)
  have hc : ContinuousOn y segment := rec_cont hr hn
  rw [← segment_eq] at hu
  have hg : ContinuousOn G segment := by
    unfold G
    exact ((p.2.continuous.continuousOn.sub
      (continuousOn_const.mul p.1.continuous.continuousOn)).mul hc).div
      (continuousOn_const.add (continuousOn_const.mul hc)) hu
  have hs (t : ℝ) (ht : t ∈ segment) :
      HasDerivWithinAt F (p.1.eval t + G t) segment t := by
    have he := (rec_primitive (hu t ht)).comp_hasDerivWithinAt t (rec_deriv hr hn ht)
    have hy : y t ≠ 0 := rec_ne hr hn ht
    have hd : 1+u*y t ≠ 0 := hu t ht
    convert he.neg using 1
    · rfl
    change p.1.eval t + G t = -(y t / (1+u*y t) * -(p.1.eval t/y t+p.2.eval t))
    unfold G; field_simp; ring
  have hf : ContinuousOn F segment := fun t ht => (hs t ht).continuousWithinAt
  rw [← intervalIntegral.integral_add (p.1.continuous.intervalIntegrable _ _)
    (hg.intervalIntegrable (μ := MeasureTheory.volume)),
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (-1:ℝ) ≤ 1)
      (segment_eq ▸ hf) (fun t ht => (hs t (by rw [segment_eq]; exact Ioo_subset_Icc_self ht)).hasDerivAt
        (by rw [segment_eq]; exact Icc_mem_nhds ht.1 ht.2))
      ((p.1.continuous.continuousOn.add hg).intervalIntegrable)]
  simp [F,y,rec_start hr,rec_end hr]

end
end SmalePugh.Proof.Cub
end

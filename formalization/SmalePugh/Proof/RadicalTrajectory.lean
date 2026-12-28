module

public import SmalePugh.Proof.InverseFactor
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith

/-!
# Solving the unperturbed path and evaluating the integrating factor
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Variation
open SmalePugh.Support
@[expose] public section

open Polynomial Moments Arc


variable {a u r : ℝ} {q : Pair}

abbrev coeffAt (a : ℝ) (p : Polynomial ℝ) : Arc a 1 ℝ := Arc.coeff a 1 p

def reference (q : Pair) (u r : ℝ) (t : ℝ) : ℝ :=
  r / Real.sqrt (1-2*u*q.1.eval t)

theorem reference_solves (ha : a ≤ 1) (he : ends a q.1)
    (hu : allowed a q u) (hr : r^2 = u) :
    Solves (perturb q 0) a 1 r (reference q u r) := by
  have hh (t : ℝ) (ht : t ∈ uIcc a 1) : HasDerivAt (reference q u r)
      (velocity (perturb q 0) t (reference q u r t)) t := by
    rw [uIcc_of_le ha] at ht
    have hs := hu t ht
    have hn := (Real.sqrt_pos.mpr hs).ne'
    have hp := ((q.1.hasDerivAt t).const_mul (2*u)).const_sub 1
    have h := (hasDerivAt_const t r).div (HasDerivAt.sqrt hp hs.ne') hn
    convert h using 1
    · rfl
    simp only [velocity,perturb,reference,eval_mul,eval_C,show ∀ x : ℝ, algebraMap ℝ ℝ x = x from
      fun _ => rfl,zero_mul,add_zero]
    field_simp
    rw [← hr]; ring
  exact ⟨by simp [reference,he.1],fun t ht => (hh t ht).continuousAt.continuousWithinAt,
    fun t ht => (hh t ht).hasDerivWithinAt⟩

theorem zero_integral (a : ℝ) {P : Polynomial ℝ} (he : ends a P) :
    Arc.J (coeffAt a P.derivative) (final a 1) = 0 := by
  rw [coeffAt,J_coeff,Cub.integral_derivative,he.1,he.2,sub_self,map_zero]

theorem scaled_coeff (a ε : ℝ) (P : Polynomial ℝ) :
    coeffAt a (C ε * P) = ε • coeffAt a P := by
  ext t
  simp [coeffAt]

theorem factor_radical (ha : a ≤ 1) (he : ends a q.1)
    (hu : allowed a q u) (hr : r^2 = u) (hn : r ≠ 0)
    {x : Arc a 1 ℝ} (hx : IVP (coeffAt a q.1.derivative) ((0:ℝ) • coeffAt a q.2) r x) :
    Arc.J (coeffAt a q.2 * factor (coeffAt a q.1.derivative) ((0:ℝ) • coeffAt a q.2) x)
      (final a 1) = radical a q u := by
  have hy := reference_solves ha he hu hr
  have hv := ivp_of_solves hy
  change IVP (coeffAt a q.1.derivative) (coeffAt a (C 0*q.2)) r _ at hv
  rw [scaled_coeff] at hv
  refine J_eq _ (f := fun t => q.2.eval t * Real.sqrt (1-2*u*q.1.eval t)) ?_ (final a 1)
  intro t
  rw [ContinuousMap.mul_apply]
  congr 1
  have ht : x t = reference q u r t := by rw [hx.unique hv,Arc.restrict_apply]
  have H := factor_value hx t
  rw [ht,reference,div_mul_eq_mul_div] at H
  have hs := (Real.sqrt_pos.mpr (hu t (uIcc_of_le ha ▸ t.2))).ne'
  exact mul_left_cancel₀ hn ((div_eq_iff hs).mp H)

end
end SmalePugh.Proof.Variation
end

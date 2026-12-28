module

public import SmalePugh.Proof.KernelCoords
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Reduction of the three radical integrals to the period basis
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.PF
open SmalePugh.Support
@[expose] public section

open Bern

open Cubic Cubic.Kernels Polynomial


variable {y : ℝ}

def basisMap (v : Vec) : Vec := ![v 0, -2*v 1,4/11*v 0 - 8/77*v 1 - 12/11*v 2]

def testFun (v : Vec) (t : ℝ) := v 0 + v 1*U.derivative.eval t + v 2*L.derivative.eval t

theorem eval_numer (v : Vec) (t : ℝ) : (numer v).eval t = testFun v t := by
  simp [numer,testFun]

theorem raw_int (hy : 0 < y) {g : ℝ → ℝ} (h : Continuous g) :
    IntervalIntegrable (fun t => g t / Real.sqrt (y^2+W.eval t)) MeasureTheory.volume (-1) 1 := by
  have he := uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)
  exact (h.continuousOn.div (continuous_const.add W.continuous).sqrt.continuousOn
    (fun _ ht => (Real.sqrt_pos.mpr (root_pos hy (he.subset ht))).ne')).intervalIntegrable

theorem raw_W (hy : 0 < y) : raw W.derivative y = 0 := by
  let h := fun t => 2 * Real.sqrt (y^2+W.eval t)
  have hd (t : ℝ) (ht : t ∈ uIcc (-1:ℝ) 1) :
      HasDerivAt h (W.derivative.eval t/Real.sqrt (y^2+W.eval t)) t := by
    have hp := root_pos hy ((uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)).subset ht)
    convert (((W.hasDerivAt t).const_add (y^2)).sqrt hp.ne').const_mul 2 using 1
    ring
  rw [raw,intervalIntegral.integral_eq_sub_of_hasDerivAt hd (raw_int hy W.derivative.continuous)]
  norm_num [h,W_eval]

theorem raw_linear (hy : 0 < y) (v : Vec) :
    (∫ t in (-1:ℝ)..1, (v 0+v 1*t+v 2*t^2)/Real.sqrt (y^2+W.eval t)) =
      dot v (fun i => scale y * periods (coord y) i) := by
  have hh (i : Idx) := (raw_int hy (continuous_id'.pow i.val)).const_mul (v i)
  simp only [Pi.pow_apply] at hh
  simp only [dot,scaled_period,← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_add (hh 0) (hh 1),
    ← intervalIntegral.integral_add ((hh 0).add (hh 1)) (hh 2)]
  congr 1; funext t; simp [add_div]; ring

theorem raw_basis (hy : 0 < y) (i : Idx) :
    raw (basis i) y = scale y * basisMap (periods (coord y)) i := by
  fin_cases i
  · simpa [raw,basis,basisMap] using (scaled_period y 0).symm
  · have he := raw_linear hy ![0,-2,0]
    simp only [dot,Matrix.cons_val] at he
    simp only [raw,basis,basisMap,Fin.reduceFinMk,Matrix.cons_val,Cub.deriv_U]
    simp only [zero_mul,add_zero,zero_add] at he
    rw [he]; ring
  let v : Vec := ![4/11,-8/77,-12/11]
  let g := fun t => v 0+v 1*t+v 2*t^2
  have hg : Continuous g :=
    (continuous_const.add (continuous_const.mul continuous_id')).add
      (continuous_const.mul (continuous_id'.pow 2))
  have hq : (∫ t in (-1:ℝ)..1, L.derivative.eval t/Real.sqrt (y^2+W.eval t)) =
      (∫ t in (-1:ℝ)..1, g t/Real.sqrt (y^2+W.eval t)) + 1/11*raw W.derivative y := by
    rw [raw,← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (raw_int hy hg) ((raw_int hy W.derivative.continuous).const_mul _)]
    congr 1; funext t
    simp only [g,v,Matrix.cons_val,W_rate,Cub.deriv_L]; ring
  change raw L.derivative y = _
  rw [raw,hq,raw_W hy]
  unfold g
  rw [raw_linear hy]
  simp only [v,dot,basisMap,Fin.reduceFinMk,Matrix.cons_val]
  ring


end
end SmalePugh.Proof.PF
end

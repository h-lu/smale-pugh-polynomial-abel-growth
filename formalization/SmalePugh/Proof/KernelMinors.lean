module

public import SmalePugh.Proof.KernelJets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Strict Wronskian inequalities, including the reciprocal endpoint
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.PF
open SmalePugh.Support
@[expose] public section

open Bern

open Cubic Cubic.Kernels Polynomial


variable {K : ℝ → Vec} {y : ℝ}

theorem basis_cross (r s : Vec) :
    cross (basisMap r) (basisMap s) = -2*cross r s := by
  simp only [cross,basisMap,Matrix.cons_val]; ring

theorem basis_det (r s t : Vec) :
    det (basisMap r) (basisMap s) (basisMap t) = 24/11*det r s t := by
  simp only [det,cross,basisMap,Matrix.cons_val]; ring

theorem Regular.cross_eq (h : Regular K) (hy : 0 < y) :
    cross (K y) (slope K y) = 4*scale y^5 * cross (periods (coord y)) (slope periods (coord y)) := by
  have hh : cross (K y) (slope K y) = scale y*w y * cross (T y) (T₁ y) := by
    simp only [cross,h.value hy,h.first hy]; ring
  rw [hh,T,T₁,basis_cross,w,v]
  ring

theorem Regular.det_eq (h : Regular K) (hy : 0 < y) :
    det (K y) (slope K y) (slope (slope K) y) = -(192/11)*scale y^12 *
      det (periods (coord y)) (slope periods (coord y)) (slope (slope periods) (coord y)) := by
  have hh : det (K y) (slope K y) (slope (slope K) y) =
      scale y*w y*(w y*v y) * det (T y) (T₁ y) (T₂ y) := by
    simp only [det,cross,h.value hy,h.first hy,h.second hy]
    ring
  rw [hh,T,T₁,T₂,basis_det,w,v]
  ring

def wrTwo (K : ℝ → Vec) (y : ℝ) := cross (K y) (slope K y)
def wrThree (K : ℝ → Vec) (y : ℝ) := det (K y) (slope K y) (slope (slope K) y)

theorem extend_le {f g : ℝ → ℝ} (hy : 0 ≤ y) (hf : ContinuousAt f y) (hg : ContinuousAt g y)
    (h : ∀ z > 0, f z ≤ g z) : f y ≤ g y :=
  le_of_tendsto_of_tendsto (hf.tendsto.mono_left nhdsWithin_le_nhds)
    (hg.tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_mem_nhdsWithin.mono fun z (hz : z ∈ Ioi y) => h _ (hy.trans_lt hz))

theorem Regular.strict (h : Regular K) (hy : 0 ≤ y) :
    0 < wrTwo K y ∧ wrThree K y < 0 := by
  have hc (i : Idx) := (h.analytic _ hy i).continuousAt
  have hc₁ (i : Idx) : ContinuousAt (fun z => slope K z i) y :=
    (h.analytic _ hy i).deriv.continuousAt
  have hc₂ (i : Idx) : ContinuousAt (fun z => slope (slope K) z i) y :=
    (h.analytic _ hy i).deriv.deriv.continuousAt
  have hc' (i j : Idx) := ((hc i).mul (hc₁ j)).sub ((hc₁ i).mul (hc j))
  have ht : ContinuousAt (wrTwo K) y := hc' 0 1
  have hd : ContinuousAt (wrThree K) y :=
    ((((hc' 0 1).mul (hc₂ 2)).add ((hc' 1 2).mul (hc₂ 0))).add ((hc' 2 0).mul (hc₂ 1)))
  have hs := scale_pos y
  have hx := coord_pos y
  constructor
  · refine lt_of_lt_of_le (show 0 < 4*scale y^5*(1/20) by positivity)
      (extend_le (f := fun z => 4*scale z^5*(1/20)) hy
        ((continuous_const.mul (scale_cont.pow _)).mul continuous_const).continuousAt ht ?_)
    intro z hz
    rw [wrTwo,h.cross_eq hz]
    exact mul_le_mul_of_nonneg_left (periods_equation.minors (coord_mem hz)).1
      (by have := scale_pos z; positivity)
  refine lt_of_le_of_lt (extend_le (g := fun z => -(192/11)*scale z^12*(coord z^2/10)) hy hd
    ((continuous_const.mul (scale_cont.pow _)).mul ((coord_cont.pow _).div_const _)).continuousAt ?_)
    (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (by positivity)) (by positivity))
  intro z hz
  rw [wrThree,h.det_eq hz]
  exact mul_le_mul_of_nonpos_left (periods_equation.minors (coord_mem hz)).2
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (pow_nonneg (scale_pos _).le _))

end
end SmalePugh.Proof.PF
end

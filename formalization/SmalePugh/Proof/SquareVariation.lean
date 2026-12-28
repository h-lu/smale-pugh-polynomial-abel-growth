module

public import SmalePugh.Proof.MatchCoordinates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# The first variation in the squared reciprocal coordinate
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Match
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open scoped unitInterval ContDiff
open Polynomial


open Arc Cubic.Kernels
variable {k y a : ℝ} {A B x : Arc a 0 ℝ}

def vertical (y : ℝ) (A B x : Arc a 0 ℝ) : Arc a 0 ℝ :=
  Arc.const a 0 y * Arc.E (-Arc.J (A*x^2+B*x))

theorem vertical_analytic (y : ℝ) {A B x : ℝ → Arc a 0 ℝ}
    (hA : AnalyticAt ℝ A 0) (hB : AnalyticAt ℝ B 0) (hx : AnalyticAt ℝ x 0) :
    AnalyticAt ℝ (fun t => vertical y (A t) (B t) (x t)) 0 :=
  analyticAt_const.mul (Arc.analytic_E (((Arc.J.analyticAt _).comp
    ((hA.mul (hx.pow 2)).add (hB.mul hx))).neg))

theorem vertical_mul (hy : 0 < y) (hx : IVP A B (k/y) x) (t : uIcc a 0) :
    x t * vertical y A B x t = k := by
  have he : x * vertical y A B x = Arc.const a 0 k := by
    unfold vertical
    conv => lhs; lhs; rw [hx.factor]
    rw [mul_mul_mul_comm,E_cancel,mul_one]
    ext s
    simp [hy.ne']
  simpa only [ContinuousMap.mul_apply,Arc.const_apply] using DFunLike.congr_fun he t

theorem vertical_eq (hy : 0 < y) (hk : k^2 = 2) (hx : IVP A B (k/y) x) (t : uIcc a 0) :
    k/x t = vertical y A B x t := by
  have hm := vertical_mul hy hx t
  have hn : x t ≠ 0 := by intro e; rw [e,zero_mul] at hm; rw [← hm] at hk; norm_num at hk
  exact (div_eq_iff hn).mpr (hm.symm.trans (mul_comm _ _))

theorem vertical_square (hy : 0 < y) (hk : k^2 = 2) (hx : IVP A B (k/y) x) (t : uIcc a 0) :
    square k (x t) = y^2/4 - Arc.J A t - k/2 * Arc.J (B*vertical y A B x) t := by
  let Y := vertical y A B x
  have hd : Rate Y (-(Y*(A*x^2+B*x))) :=
    ((rate_const y).mul (rate_J (A*x^2+B*x)).neg.exp).congr (by unfold Y vertical; ring)
  have h : Rate (Y*Y) (((-4:ℝ)) • A + (-2*k:ℝ) • (B*Y)) := by
    apply (hd.mul hd).congr
    ext s
    simp only [ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul,
      ContinuousMap.neg_apply,ContinuousMap.mul_apply,ContinuousMap.pow_apply]
    have he : x s * Y s = k := vertical_mul hy hx s
    have he' : (x s * Y s)^2 = 2 := by rw [he,hk]
    linear_combination -2*A s*he' - 2*B s*Y s*he
  have hi := h.integral t
  have h₀ : Y (Arc.initial a 0) = y := by simp [Y,vertical,NormedSpace.exp_zero]
  simp only [map_add,map_smul,ContinuousMap.add_apply,ContinuousMap.smul_apply,
    smul_eq_mul,ContinuousMap.mul_apply,h₀] at hi
  rw [square,vertical_eq hy hk hx]
  change Y t ^ 2/4 = _ - k/2 * Arc.J (B*Y) t
  linear_combination -hi/4

def leftCoeff (a : ℝ) (v : Dir) (s : ℝ) : Arc a 0 ℝ :=
  Arc.coeff a 0 (pair (line v s)).1
def rightCoeff (a : ℝ) (v : Dir) (s : ℝ) : Arc a 0 ℝ :=
  Arc.coeff a 0 (pair (line v s)).2

theorem left_coeff (a : ℝ) (v : Dir) (s : ℝ) :
    leftCoeff a v s = Arc.coeff a 0 (pair base).1 + Arc.const a 0 (s*v.1) := by
  ext t
  rw [leftCoeff,line_eq]
  simp

theorem right_coeff (a : ℝ) (v : Dir) (s : ℝ) :
    rightCoeff a v s = s • Arc.coeff a 0 (numer v.2) := by
  ext t
  rw [rightCoeff,line_eq]
  simp

theorem half_family (a : ℝ) (v : Dir) :
    AnalyticAt ℝ (leftCoeff a v) 0 ∧ AnalyticAt ℝ (rightCoeff a v) 0 := by
  simp only [funext (left_coeff a v),funext (right_coeff a v)]
  exact ⟨analyticAt_const.add (((Arc.const a 0 (K := ℝ)).analyticAt _).comp
    (analyticAt_id.mul analyticAt_const)),analyticAt_id.smul analyticAt_const⟩

end
end SmalePugh.Proof.Match
end

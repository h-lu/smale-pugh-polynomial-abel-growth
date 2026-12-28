module

public import SmalePugh.Proof.PrimitiveBasis
import Mathlib.Tactic.Linarith

/-!
# The inverse time equation near an endpoint of the Abel segment
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Match
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open scoped unitInterval ContDiff
open Polynomial


abbrev Edge (a : ℝ) := a = -1 ∨ a = 1
abbrev Data := Cubics × ℝ
abbrev Initial := Data × ℝ

def den (k : ℝ) (q : Cubics) (y t : ℝ) : ℝ :=
  2*(cubic q.1).eval t + k*y*(cubic q.2).eval t

theorem den_base {a : ℝ} (ha : Edge a) (k : ℝ) : 0 < a * den k base 0 a := by
  rcases ha with rfl | rfl <;> norm_num [den,Cub.eval_cubic,base]

def tau : Curve ℝ := ⟨Subtype.val,continuous_subtype_val⟩

def applyC (v : Fin 4 → ℝ) (x : Curve ℝ) : Curve ℝ :=
  ∑ i, Curve.const (v i) * x^i.val

@[simp] theorem applyC_eval (v : Fin 4 → ℝ) (x : Curve ℝ) (t : I) :
    applyC v x t = (cubic v).eval (x t) := by
  simp only [applyC,cubic,ContinuousMap.sum_apply,ContinuousMap.mul_apply,Curve.const_apply,
    ContinuousMap.pow_apply,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]

def curveDen (k : ℝ) (z : Initial × Curve ℝ) : Curve ℝ :=
  Curve.const 2 * applyC z.1.1.1.1 z.2 +
    Curve.const (k*z.1.1.2) * tau * applyC z.1.1.1.2 z.2

@[simp] theorem curveDen_eval (k : ℝ) (z : Initial × Curve ℝ) (t : I) :
    curveDen k z t = den k z.1.1.1 (z.1.1.2*t) (z.2 t) := by
  simp [curveDen,den,tau,mul_assoc]

theorem analytic_curveDen (k : ℝ) (z : Initial × Curve ℝ) :
    AnalyticAt ℝ (curveDen k) z := by
  have h : AnalyticAt ℝ (fun w : Initial × Curve ℝ => w.1.1) z :=
    analyticAt_fst.comp analyticAt_fst
  have hq := analyticAt_fst.comp h
  have hc : AnalyticAt ℝ (fun w : Initial × Curve ℝ => Curve.const (k*w.1.1.2)) z :=
    ((Curve.const (E := ℝ)).analyticAt _).comp ((analyticAt_const (v := k)).mul (analyticAt_snd.comp h))
  exact (analyticAt_const.mul (poly_substitute (analyticAt_fst.comp hq) analyticAt_snd)).add
    ((hc.mul analyticAt_const).mul (poly_substitute (analyticAt_snd.comp hq) analyticAt_snd))

def initial (a : ℝ) : Initial := ((base,0),a)
def start (a : ℝ) := (initial a,Curve.const a)

theorem den_unit {a : ℝ} (ha : Edge a) (k : ℝ) : IsUnit (curveDen k (start a)) := by
  have he : curveDen k (start a) = (ContinuousMap.C (α := I) (A := ℝ)) (den k base 0 a) := by
    ext t
    rw [curveDen_eval]
    change den k base (0 * (t:ℝ)) a = algebraMap ℝ ℝ (den k base 0 a)
    rw [zero_mul]
    rfl
  rw [he]
  exact (isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul (den_base ha k).ne')).map _

def timePart (k : ℝ) (z : Initial × Curve ℝ) : Curve ℝ :=
  -tau * Ring.inverse (curveDen k z)

def timeField (k : ℝ) (z : Initial × Curve ℝ) : Curve ℝ :=
  z.1.1.2^2 • timePart k z

theorem analytic_timePart {a : ℝ} (ha : Edge a) (k : ℝ) :
    AnalyticAt ℝ (timePart k) (start a) := by
  have hi : AnalyticAt ℝ Ring.inverse (curveDen k (start a)) :=
    analyticAt_inverse (den_unit ha k).unit
  exact analyticAt_const.mul (hi.comp (analytic_curveDen k _))

theorem timeField_zero (a k : ℝ) (x : Curve ℝ) : timeField k (initial a,x) = 0 := by
  simp [timeField,initial]

theorem solve_time {a : ℝ} (ha : Edge a) (k : ℝ) :
    ∃ u : Initial → Curve ℝ, AnalyticAt ℝ u (initial a) ∧ u (initial a) = Curve.const a ∧
      ∀ᶠ z in 𝓝 (initial a), u z = Curve.const z.2 + Curve.J (timeField k (z,u z)) := by
  have hf : AnalyticAt ℝ (timeField k) (initial a,Curve.const a) :=
    ((analyticAt_snd.comp (analyticAt_fst.comp analyticAt_fst)).pow 2).smul (analytic_timePart ha k)
  exact Curve.solve hf analyticAt_snd (fun u v t _ => by rw [timeField_zero,timeField_zero])
    (by rw [timeField_zero,map_zero,add_zero]; rfl)

theorem timeField_eval {k : ℝ} {z : Initial × Curve ℝ} (h : IsUnit (curveDen k z)) (t : I) :
    timeField k z t = -z.1.1.2^2 * t / den k z.1.1.1 (z.1.1.2*t) (z.2 t) := by
  have hi := DFunLike.congr_fun (Ring.mul_inverse_cancel _ h) t
  rw [ContinuousMap.mul_apply, curveDen_eval,ContinuousMap.one_apply] at hi
  simp only [timeField,timePart,ContinuousMap.smul_apply,smul_eq_mul,ContinuousMap.mul_apply,
    ContinuousMap.neg_apply,show tau t = (t:ℝ) from rfl]
  rw [eq_div_iff (left_ne_zero_of_mul (hi ▸ one_ne_zero : _ ≠ (0:ℝ)))]
  linear_combination -z.1.1.2^2 * (t:ℝ) * hi

end
end SmalePugh.Proof.Match
end

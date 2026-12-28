module

public import SmalePugh.Proof.KernelZeros
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The radical primitive of each critical-point integral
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

theorem level_cont (f : Polynomial ℝ) : Continuous (F f) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun y t => f.eval t * Real.sqrt (y^2+W.eval t)) _ (-1) 1
  exact (f.continuous.comp continuous_snd).mul
    (((continuous_fst.pow 2).add (W.continuous.comp continuous_snd)).sqrt)

theorem level_pos (y : ℝ) : 0 < F 1 y := by
  simp only [F,eval_one,one_mul]
  refine intervalIntegral.integral_pos (by norm_num)
    (continuous_const.add W.continuous).sqrt.continuousOn
    (fun _ _ => Real.sqrt_nonneg _) ⟨0,by norm_num,?_⟩
  exact Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (W_positive (by constructor <;> norm_num)))

theorem level_deriv (f : Polynomial ℝ) (hy : 0 < y) :
    HasDerivAt (F f) (y * raw f y) y := by
  rw [raw,← intervalIntegral.integral_const_mul]
  refine fixed_derivative (s := Ioi 0)
    (F := fun z t => f.eval t * Real.sqrt (z^2+W.eval t))
    (G := fun z t => z * (f.eval t / Real.sqrt (z^2+W.eval t)))
    isOpen_Ioi hy ?_ ?_ ?_
  · exact ((f.continuous.comp continuous_snd).mul
      (((continuous_fst.pow 2).add (W.continuous.comp continuous_snd)).sqrt)).continuousOn
  · exact continuous_fst.continuousOn.mul ((f.continuous.comp continuous_snd).continuousOn.div
      ((continuous_fst.pow 2).add (W.continuous.comp continuous_snd)).sqrt.continuousOn
      (fun _ h => (Real.sqrt_pos.mpr (root_pos h.1 h.2)).ne'))
  intro z hz t ht
  have hp := root_pos hz ht
  convert ((((hasDerivAt_id' z).fun_pow 2).add_const (W.eval t)).sqrt hp.ne').const_mul
    (f.eval t) using 1
  norm_num; ring

theorem raw_combo (h : Regular K) (a : Vec) (hy : 0 < y) :
    raw (numer a) y = combo K a y := by
  have h₀ := (raw_int hy (1:Polynomial ℝ).continuous).const_mul (a 0)
  have h₁ := (raw_int hy U.derivative.continuous).const_mul (a 1)
  have h₂ := (raw_int hy L.derivative.continuous).const_mul (a 2)
  simp only [combo,dot,h.eq _ hy,raw,basis,Matrix.cons_val,← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_add h₀ h₁,
    ← intervalIntegral.integral_add (h₀.add h₁) h₂]
  congr 1; funext t
  rw [eval_numer,testFun,eval_one]
  ring

def level (a : Vec) := F (numer a)

theorem Regular.level_rate (h : Regular K) (a : Vec) (hy : 0 < y) :
    HasDerivAt (level a) (y * combo K a y) y := by
  rw [← raw_combo h a hy]; exact level_deriv _ hy

theorem polynomial_mean (a : Vec) :
    (∫ t in (-1:ℝ)..1, (numer a).eval t) = 2*a 0 := by
  have hu := U.derivative.continuous.intervalIntegrable (μ := MeasureTheory.volume) (-1) 1
  have hl := L.derivative.continuous.intervalIntegrable (μ := MeasureTheory.volume) (-1) 1
  simp only [eval_numer,testFun]
  rw [intervalIntegral.integral_add (intervalIntegrable_const.add (hu.const_mul _)) (hl.const_mul _),
    intervalIntegral.integral_add intervalIntegrable_const (hu.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,intervalIntegral.integral_const,
    Cub.integral_derivative,Cub.integral_derivative]
  norm_num [Cub.eval_L,Cub.eval_U]

end
end SmalePugh.Proof.PF
end

module

public import SmalePugh.Support.Moments
public import SmalePugh.Proof.Parameters
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Linarith

/-!
# Recurrence for moments of the limiting polynomial
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Scales
open SmalePugh.Support
@[expose] public section


open Polynomial Support.Moments MeasureTheory

def up (l i : ℕ) (x : ℝ) := (l:ℝ)*x+i+1
def down (l i : ℕ) (x : ℝ) := ((l:ℝ)+1)*x+i+2
def weight (l e i : ℕ) (t : ℝ) := t^(l*e+i)*(1-t)^e
def B (l e i : ℕ) := ∫ t in (0:ℝ)..1, weight l e i t

@[fun_prop] theorem weight_cont (l e i : ℕ) : Continuous (weight l e i) := by
  unfold weight; fun_prop

theorem B_pos (l e i : ℕ) : 0 < B l e i := by
  apply intervalIntegral.integral_pos zero_lt_one (weight_cont _ _ _).continuousOn
  · intro t ht
    exact mul_nonneg (pow_nonneg ht.1.le _) (pow_nonneg (sub_nonneg.mpr ht.2) _)
  exact ⟨1/2,by norm_num,mul_pos (pow_pos (by norm_num) _) (pow_pos (by norm_num) _)⟩

theorem beta_sum (l e : ℕ) (F : Polynomial ℝ) :
    ∑ i ∈ Finset.range (F.natDegree+1), F.coeff i*B l e i = beta (l+1) e F := by
  unfold B beta
  simp_rw [← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_finsetSum (f := fun i z => F.coeff i*weight l e i z)
    (fun i _ => ((weight_cont l e i).intervalIntegrable _ _).const_mul _)]
  apply intervalIntegral.integral_congr
  intro z _
  simp only [W,Nat.add_sub_cancel,eval_mul,eval_pow,eval_sub,eval_one,eval_X,
    eval_eq_sum_range (p := F),Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by
    simp only [weight,pow_add,pow_mul,mul_pow]; ring

theorem recurrence (l e i : ℕ) :
    down l i e*B l e (i+1) = up l i e*B l e i := by
  let a := l*e+i
  let P := fun z : ℝ => z^(a+1)*(1-z)^(e+1)
  let D := fun z : ℝ => up l i e*weight l e i z - down l i e*weight l e (i+1) z
  have hD : IntervalIntegrable D volume 0 1 :=
    (((weight_cont _ _ _).intervalIntegrable _ _).const_mul _).sub
      (((weight_cont _ _ _).intervalIntegrable _ _).const_mul _)
  have h' (z : ℝ) : HasDerivAt P (D z) z := by
    convert (((hasDerivAt_id' z).pow (a+1)).mul
      (((hasDerivAt_id' z).const_sub 1).pow (e+1))) using 1
    simp only [D,weight,Pi.pow_apply,Nat.add_sub_cancel,
      show l*e+(i+1) = a+1 by omega,show l*e+i = a by rfl,pow_succ]
    simp only [a,up,down,Nat.cast_add,Nat.cast_one,Nat.cast_mul]
    ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => h' z) hD
  have h₀ : P 0 = 0 := by simp [P]
  have h₁ : P 1 = 0 := by simp [P]
  rw [h₀,h₁,sub_zero] at he
  unfold D at he
  rw [intervalIntegral.integral_sub
      (((weight_cont _ _ _).intervalIntegrable _ _).const_mul _)
      (((weight_cont _ _ _).intervalIntegrable _ _).const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at he
  exact (sub_eq_zero.mp he).symm

end
end SmalePugh.Proof.Scales
end

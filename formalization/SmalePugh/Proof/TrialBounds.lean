module

public import SmalePugh.Proof.TrialChecks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-!
# Certified uniform and weighted estimates for the trial functions
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.PF
open SmalePugh.Support
@[expose] public section

open Bern


theorem check3.imp {r : Idx → Bool} (h : check3 r = true) (i : Idx) : r i = true := by
  rw [check3,Bool.and_eq_true,Bool.and_eq_true] at h
  fin_cases i
  · exact h.1.1
  · exact h.1.2
  exact h.2

variable {x : ℝ}

theorem values_le (hx : x ∈ Ico (0:ℝ) 1) {l : Idx → Co} {i : Idx}
    (h : bound (4*den) 64 (l i) = true) : |values l x i| ≤ 4 := by
  rw [values,abs_div,abs_of_pos den_pos,div_le_iff₀ den_pos]
  simpa only [Int.cast_mul,Int.cast_ofNat] using bound.abs hx h

theorem shape_bounds (hx : x ∈ Ico (0:ℝ) 1) (i : Idx) :
    |f x i| ≤ 4 ∧ |f₁ x i| ≤ 4 ∧ |f₂ x i| ≤ 4 := by
  have h := check3.imp shape_ok i
  rw [Bool.and_eq_true,Bool.and_eq_true] at h
  exact ⟨values_le hx h.1.1,values_le hx h.1.2,values_le hx h.2⟩

theorem res_bound (hx : x ∈ Ico (0:ℝ) 1) (i : Idx) :
    |res x i| ≤ x^4/1000000 ∧ |res₁ x i| ≤ x^3/10000 := by
  have h := check3.imp res_ok i
  rw [Bool.and_eq_true,under,under,Bool.and_eq_true,Bool.and_eq_true] at h
  have hd := den_pos
  constructor
  · have hm := ev_abs hx 72 h.1
    rw [ev_times,ev_shift hx.2 71,ev_shift hx.2 70,ev_shift hx.2 69,ev_shift hx.2 68,
      ev_times,ev_binom hx.2,abs_mul,Int.cast_ofNat,abs_of_pos (by norm_num : (0:ℝ) < 1000000)] at hm
    rw [res,abs_div,abs_of_pos hd]
    field_simp
    linarith
  have hm := ev_abs hx 72 h.2
  rw [ev_times,ev_shift hx.2 71,ev_shift hx.2 70,ev_shift hx.2 69,
    ev_times,ev_binom hx.2,abs_mul,Int.cast_ofNat,abs_of_pos (by norm_num : (0:ℝ) < 10000)] at hm
  rw [res₁,abs_div,abs_of_pos hd]
  field_simp
  linarith

theorem cross_bound (hx : x ∈ Ico (0:ℝ) 1) :
    1/10 ≤ cross (f x) (f₁ x) := by
  have hm := ev_le hx 128 second_ok
  simp only [ev_times,second,ev_minus,ev_prod 64 64,ev_binom hx.2,Int.cast_pow,Int.cast_ofNat] at hm
  have hd := den_pos
  unfold cross f f₁ values
  field_simp
  linarith

theorem det_bound (hx : x ∈ Ico (0:ℝ) 1) :
    x^2/5 ≤ det (f x) (f₁ x) (f₂ x) := by
  have hm := ev_le hx 192 third_ok
  rw [ev_shift hx.2 191,ev_shift hx.2 190] at hm
  simp only [ev_times,third,low,ev_plus,ev_prod 128 64,ev_minus,ev_prod 64 64,ev_binom hx.2,
    Int.cast_pow,Int.cast_ofNat] at hm
  have hd := den_pos
  unfold det cross f f₁ f₂ values
  field_simp
  linarith

end
end SmalePugh.Proof.PF
end

module

public import SmalePugh.Proof.FiberPairs
import Mathlib.Tactic.Linarith

/-!
# The single high-level sign change
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Radical
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Polynomial Cub

def pairLevel (r : ℝ) := levelNum r/(4*r^2)

theorem level_id {u v : ℝ} (hz : pairEq u v = 0) (hr : 0 < -(u+v)) :
    Y u = pairLevel (-(u+v)) := by
  unfold pairLevel
  rw [eq_div_iff (by positivity),mul_comm]
  exact pair_level hz

theorem level_cmp {r s : ℝ} (hr : 10 ≤ r) (hs : 10 ≤ s) (ha : 232 ≤ r^2+s^2)
    (h : r ≤ s) : pairLevel r ≤ pairLevel s := by
  have hp : 0 < r := by linarith
  have hq : 0 < s := by linarith
  unfold pairLevel
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hb : 0 ≤ (s^2-r^2)*(r^2*s^2*(r^2+s^2-232)+65536) :=
    mul_nonneg (by nlinarith) (by have := sub_nonneg.mpr ha; positivity)
  unfold levelNum
  linear_combination 4*hb

theorem last_change : ∃ s ∈ Ioo (15:ℝ) 16, pairSign s = 0 ∧ pairLevel s ∈ Ioo 3000 6000 := by
  have hc : Continuous pairSign := by unfold pairSign; fun_prop
  obtain ⟨s,hs,he⟩ := intermediate_value_Ioo (by norm_num : (15:ℝ) ≤ 16)
    hc.continuousOn (show 0 ∈ _ by norm_num [pairSign])
  refine ⟨s,hs,he,?_,?_⟩
  · exact (by norm_num [pairLevel,levelNum] : 3000 < pairLevel 15).trans_le
      (level_cmp (by norm_num) (by linarith [hs.1]) (by nlinarith [hs.1]) hs.1.le)
  exact lt_of_le_of_lt (level_cmp (by linarith [hs.1]) (by norm_num : (10:ℝ) ≤ 16)
    (by nlinarith) hs.2.le) (by norm_num [pairLevel,levelNum])

theorem pair_large {u v s : ℝ} (huv : u < v) (he : Y u = Y v)
    (hr : 10 ≤ -(u+v)) (hs : 15 < s) (hz : pairSign s = 0) :
    0 ≤ (G u-G v)*(Y u-pairLevel s) := by
  let r := -(u+v)
  have h10 : 10 ≤ r := hr
  have hp : 0 < r := by linarith
  have hd : r*(G u-G v) = 2*(v-u)*(r-2)*(r-s)*(7*(r+s)-50) := by
    rw [show r*(G u-G v) = 2*(v-u)*(r-2)*pairSign r from pair_diff (pair_zero huv.ne he)]
    unfold pairSign at *
    linear_combination 2*(v-u)*(r-2)*hz
  rw [level_id (pair_zero huv.ne he) hp]
  have hh : 0 ≤ (r-s)*(pairLevel r-pairLevel s) := by
    rcases le_total r s with h|h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
        (sub_nonpos.mpr (level_cmp h10 (by linarith) (by nlinarith) h))
    · exact mul_nonneg (sub_nonneg.mpr h)
        (sub_nonneg.mpr (level_cmp (by linarith) h10 (by nlinarith) h))
  apply nonneg_of_mul_nonneg_right _ hp
  rw [← mul_assoc,hd]
  have h₁ := sub_nonneg.mpr huv.le
  have h₂ : 0 ≤ r-2 := by linarith
  have h₃ : 0 ≤ 7*(r+s)-50 := by linarith
  change 0 ≤ 2*(v-u)*(r-2)*(r-s)*(7*(r+s)-50)*(pairLevel r-pairLevel s)
  calc
    _ ≤ 2*(v-u)*(r-2)*(7*(r+s)-50)*((r-s)*(pairLevel r-pairLevel s)) := by positivity
    _ = _ := by ring

end
end SmalePugh.Proof.Radical
end

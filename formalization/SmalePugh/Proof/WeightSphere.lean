module

public import SmalePugh.Proof.ScaledOrders
import Mathlib.Tactic.Linarith

/-!
# A compact normalization including the position of the moving root
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Weight
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Cub Inverse Polynomial
open scoped ContDiff


def exps : Fin 8 → ℕ := ![1,2,4,5,6,7,8,1]

theorem exps_ne (i : Fin 8) : exps i ≠ 0 := by fin_cases i <;> norm_num [exps]

def radial (t : Tuple) : Tuple := fun i => |t i| ^ (exps i : ℝ)⁻¹

def size (t : Tuple) : ℝ := ‖radial t‖

def divideTuple (t : Tuple) : Tuple := fun i => t i / size t ^ exps i

theorem radial_norm (t : Tuple) (i : Fin 8) :
    ‖radial t i‖ ^ exps i = |t i| := by
  rw [Real.norm_eq_abs,radial,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  exact Real.rpow_inv_natCast_pow (abs_nonneg _) (exps_ne i)

theorem size_zero : size 0 = 0 := by
  have he : radial 0 = 0 := by
    funext i
    simp [radial,Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr (exps_ne i) :
      (exps i : ℝ) ≠ 0))]
  rw [size,he,norm_zero]

theorem size_continuous : Continuous size := by
  apply Continuous.norm
  apply continuous_pi
  intro i
  exact (Real.continuous_rpow_const (q := (exps i:ℝ)⁻¹)).comp (continuous_apply i).abs

theorem size_pos {t : Tuple} (ht : t 7 ≠ 0) : 0 < size t := by
  have h := norm_le_pi_norm (radial t) 7
  have he := radial_norm t 7
  rw [show exps 7 = 1 from rfl,pow_one] at he
  exact (abs_pos.mpr ht).trans_le (he ▸ h : |t 7| ≤ size t)

theorem divide_norm {t : Tuple} (ht : 0 < size t) : ‖divideTuple t‖ = 1 := by
  have hi (i : Fin 8) : ‖divideTuple t i‖ =
      ‖radial t i‖^exps i / size t ^ exps i := by
    rw [divideTuple,Real.norm_eq_abs,abs_div,abs_pow,abs_of_pos ht,radial_norm]
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
    rw [hi,div_le_iff₀ (pow_pos ht _),one_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (radial t) i) _
  obtain ⟨i,he⟩ : ∃ i, ‖radial t i‖ = size t := by
    by_contra! h
    have h' : ‖radial t‖ < size t := (pi_norm_lt_iff ht).mpr fun i =>
      lt_of_le_of_ne (norm_le_pi_norm _ _) (h i)
    exact lt_irrefl _ h'
  have hb := norm_le_pi_norm (divideTuple t) i
  rwa [hi,he,div_self (pow_ne_zero _ ht.ne')] at hb

theorem divide_limit {u : ℕ → Tuple} (ht : Tendsto u atTop (𝓝 0))
    (he : ∀ n, u n 7 ≠ 0) :
    Tendsto (size ∘ u) atTop (𝓝 0) ∧
    ∃ t : Tuple, ‖t‖ = 1 ∧ ∃ s : ℕ → ℕ, StrictMono s ∧
      Tendsto (fun n => divideTuple (u (s n))) atTop (𝓝 t) := by
  have hm := (size_continuous.tendsto _).comp ht
  rw [size_zero] at hm
  have hs (n : ℕ) : divideTuple (u n) ∈ Metric.sphere (0:Tuple) 1 := by
    rw [Metric.mem_sphere,dist_zero_right,divide_norm (size_pos (he n))]
  obtain ⟨t,ht',s,hs',hh⟩ := (isCompact_sphere (0:Tuple) 1).tendsto_subseq hs
  rw [Metric.mem_sphere,dist_zero_right] at ht'
  exact ⟨hm,t,ht',s,hs',hh⟩

end
end SmalePugh.Proof.Weight
end

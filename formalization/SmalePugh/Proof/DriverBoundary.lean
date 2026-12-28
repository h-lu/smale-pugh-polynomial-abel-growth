module

public import SmalePugh.Proof.DriverLimit
import Mathlib.Tactic.FieldSimp

/-!
# The lower leg is stationary in height at the limit

On the upper parabola the angular denominator cancels the boundary
sweep, leaving the target scalar equation in the original time.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Lens.Frame
open Support Support.Planar Support.Lens Support.Flow
@[expose] public section

variable (A : Frame)

def edgeLaw (t κ : ℝ) : ℝ :=
  if A.pos then -(k t^A.α)*A.p.2.eval t - k t^(2*A.α)*A.p.1.eval t*κ
  else -A.p.2.eval t - A.p.1.eval t * (κ/(1-κ*A.M))

theorem upper_num (t κ : ℝ) (ht : t ∈ Icc 0 1) :
    A.numerator (t,k t) 1 κ = A.edgeLaw t κ := by
  rw [numerator,edgeLaw]
  split
  next h =>
    rw [reduced_top,reduced_top,invV,ite_eq_left h,show k t ^ (2*A.α) = k t^A.α*k t^A.α by rw [two_mul,Real.rpow_add_of_nonneg
      (k_nonneg ht) A.positive.le A.positive.le]]
    ring
  next h =>
    have he := A.data
    simp [Data,h] at he
    have hw : w A.α (t,k t) = k t := by simp only [w]; ring
    rw [one_mul,hw,R,S,invV,ite_eq_right h]
    simp only [ev]
    linear_combination he.1.2.2 t + κ/(1-κ*A.M) * he.2.2.2 t

theorem lower_num (t κ : ℝ) : A.numerator (t,0) 0 κ = 0 := by
  simp [numerator,Real.zero_rpow A.positive.ne']

theorem drive_lower {s : ℝ} (h : edgeZ s = 0) (κ : ℝ) : A.drive s 0 κ = 0 := by
  have he : (point A.α s 0).2 = k (point A.α s 0).1*0 := by
    rw [point_zero A.positive,mul_zero]; exact h
  rw [← A.drive_aux (left_mem_Ico.mpr (peak_pos A.positive)) he,
    point_zero A.positive,h,lower_num,mul_zero,zero_div]

theorem upper_den (t : ℝ) :
    D₀ A.α t 1 = 1/4-starZ A.α + (t-1/2)^2 := by
  rw [D₀_eq A.positive,k_square]
  ring

theorem drive_zero (s κ : ℝ) :
    A.drive s 0 κ = speed (s-1)*A.edgeLaw (ramp (s-1)) κ := by
  rcases le_total s 1 with h | h
  · rw [A.drive_lower (edge_left (α := A.α) h).2.1,
      speed_left (show s-1 ≤ 0 by linarith),zero_mul]
  rcases le_total s 2 with h' | h'
  · obtain ⟨ht,hz,hw⟩ := edge_top (α := A.α) ⟨h,h'⟩
    have he : (point A.α s 0).2 = k (point A.α s 0).1*1 := by
      rw [point_zero A.positive,mul_one]; exact hz
    have hb := left_mem_Ico.mpr (peak_pos A.positive)
    rw [← A.drive_aux hb he, A.denom_base hb (Or.inl rfl) he,
      point_zero A.positive,hz, A.upper_num _ _ (edge_mem s).1, A.upper_den,hw,radius_zero A.positive,← ht]
    have hn := (add_pos_of_pos_of_nonneg (sub_pos.mpr (star_lt A.positive))
      (sq_nonneg (edgeT s-1/2))).ne'
    dsimp only
    rw [div_eq_iff hn]
    ring
  · rw [A.drive_lower (edge_right (α := A.α) h').2.1,
      speed_right (show 1 ≤ s-1 by linarith),zero_mul]

theorem edgeLaw_target (t : ℝ) {y : ℝ} (hy : 0 < y) (hn : y ≠ A.M) :
    A.edgeLaw t y⁻¹ = target A.p A.pos A.α A.M t y := by
  rw [edgeLaw,target]
  split
  · rw [div_eq_mul_inv]
  · rw [reciprocal,show y⁻¹/(1-y⁻¹*A.M) = (y-A.M)⁻¹ by
      have he := sub_ne_zero.mpr hn
      rw [show 1-y⁻¹*A.M = (y-A.M)/y by field_simp]
      field_simp,div_eq_mul_inv]

end
end SmalePugh.Proof.Lens.Frame
end

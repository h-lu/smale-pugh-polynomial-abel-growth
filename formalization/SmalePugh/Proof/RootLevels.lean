module

public import SmalePugh.Proof.LevelSigns
import Mathlib.Tactic.Linarith

/-!
# Using the radical itself as variable, including a zero endpoint
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Radical
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Polynomial Cub

structure Scale (h : Hills) where
  a : ℝ
  b : ℝ
  ne : b ≠ 0
  left : 0 ≤ a
  right : 0 ≤ a + b*Y h.l

namespace Scale
variable {h : Hills} (s : Scale h)

def rad (y : ℝ) := Real.sqrt (s.a+s.b*y)
def levelAt (z : ℝ) := (z^2 - s.a)/s.b

theorem cont : Continuous s.rad := by unfold rad; fun_prop
theorem level_cont : Continuous s.levelAt := by unfold levelAt; fun_prop

theorem ok {y : ℝ} (hy : y ∈ Icc 0 (Y h.l)) : 0 ≤ s.a+s.b*y := by
  rcases lt_or_gt_of_ne s.ne with hn|hp
  · nlinarith [s.right,mul_le_mul_of_nonpos_left hy.2 hn.le]
  · exact add_nonneg s.left (mul_nonneg hp.le hy.1)

theorem pos {y : ℝ} (hy : y ∈ Ioo 0 (Y h.l)) : 0 < s.a+s.b*y := by
  rcases lt_or_gt_of_ne s.ne with hn|hp
  · linarith [s.right,mul_lt_mul_of_neg_left hy.2 hn]
  · exact add_pos_of_nonneg_of_pos s.left (mul_pos hp hy.1)

theorem rad_pos {y : ℝ} (hy : y ∈ Ioo 0 (Y h.l)) : 0 < s.rad y :=
  Real.sqrt_pos.mpr (s.pos hy)

theorem sq {y : ℝ} (hy : y ∈ Icc 0 (Y h.l)) : s.rad y ^ 2 = s.a+s.b*y :=
  Real.sq_sqrt (s.ok hy)

theorem back {y : ℝ} (hy : y ∈ Icc 0 (Y h.l)) : s.levelAt (s.rad y) = y := by
  rw [levelAt,s.sq hy,add_sub_cancel_left,mul_div_cancel_left₀ _ s.ne]

theorem inj : InjOn s.rad (Icc 0 (Y h.l)) :=
  fun _ hx _ hy he => (s.back hx).symm.trans ((congrArg s.levelAt he).trans (s.back hy))

theorem endpoints : s.rad 0 ≠ s.rad (Y h.l) :=
  fun he => h.Ypos.ne (s.inj (left_mem_Icc.mpr h.Ypos.le) (right_mem_Icc.mpr h.Ypos.le) he)

theorem range {y : ℝ} (hy : y ∈ Icc 0 (Y h.l)) :
    s.rad y ∈ uIcc (s.rad 0) (s.rad (Y h.l)) := by
  rw [mem_uIcc]
  unfold rad
  rcases lt_or_gt_of_ne s.ne with hn|hp
  · exact Or.inr ⟨Real.sqrt_le_sqrt (add_le_add_right (mul_le_mul_of_nonpos_left hy.2 hn.le) _),
      Real.sqrt_le_sqrt (add_le_add_right (mul_le_mul_of_nonpos_left hy.1 hn.le) _)⟩
  · exact Or.inl ⟨Real.sqrt_le_sqrt (add_le_add_right (mul_le_mul_of_nonneg_left hy.1 hp.le) _),
      Real.sqrt_le_sqrt (add_le_add_right (mul_le_mul_of_nonneg_left hy.2 hp.le) _)⟩

theorem from_range {z : ℝ} (hz : z ∈ uIcc (s.rad 0) (s.rad (Y h.l))) :
    ∃ y ∈ Icc 0 (Y h.l), s.rad y = z := by
  rw [← uIcc_of_le h.Ypos.le]
  exact intermediate_value_uIcc s.cont.continuousOn hz

theorem rootside {y x : ℝ} (hy : y ∈ Icc 0 (Y h.l)) (hx : x ∈ Ioo 0 (Y h.l)) :
    s.rad y-s.rad x = s.b*(y-x)/(s.rad y+s.rad x) := by
  have hn := add_pos_of_nonneg_of_pos (show 0 ≤ s.rad y from Real.sqrt_nonneg _) (s.rad_pos hx)
  apply (eq_div_iff hn.ne').mpr
  rw [mul_comm,← sq_sub_sq,s.sq hy,s.sq (Ioo_subset_Icc_self hx)]
  ring

end Scale

theorem nonzero_integral {a b : ℝ} {f : ℝ → ℝ} (hab : a ≠ b) (hf : Continuous f)
    (hp : ∀ z ∈ uIcc a b, 0 ≤ f z) (hx : ∃ z ∈ uIcc a b, f z ≠ 0) :
    (∫ z in a..b, f z) ≠ 0 := by
  obtain ⟨z,hz,hn⟩ := hx
  have h := lt_of_le_of_ne (hp _ hz) (Ne.symm hn)
  rcases lt_or_gt_of_ne hab with h₁|h₁
  · rw [uIcc_of_le h₁.le] at hp hz
    exact (intervalIntegral.integral_pos h₁ hf.continuousOn
      (fun _ hu => hp _ (Ioc_subset_Icc_self hu)) ⟨z,hz,h⟩).ne'
  rw [uIcc_of_ge h₁.le] at hp hz
  rw [intervalIntegral.integral_symm]
  exact neg_ne_zero.mpr (intervalIntegral.integral_pos h₁ hf.continuousOn
    (fun _ hu => hp _ (Ioc_subset_Icc_self hu)) ⟨z,hz,h⟩).ne'

end
end SmalePugh.Proof.Radical
end

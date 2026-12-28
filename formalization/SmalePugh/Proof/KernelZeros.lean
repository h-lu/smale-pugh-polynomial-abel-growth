module

public import SmalePugh.Proof.KernelCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# Zero counts for critical points on the full reciprocal half-line
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.PF
open SmalePugh.Support
@[expose] public section

open Bern

open Cubic Cubic.Kernels Polynomial


variable {K : ℝ → Vec} {a : Vec} {y : ℝ}

theorem nonzero_coord (ha : a ≠ 0) (h₁ : a 1 = 0) (h₂ : a 2 = 0) : a 0 ≠ 0 := by
  intro h₀; apply ha; funext i
  fin_cases i
  · exact h₀
  · exact h₁
  exact h₂

theorem derivative_between {f : ℝ → ℝ} {x y : ℝ} (h : AnalyticOnNhd ℝ f (Ici 0))
    (hx : 0 ≤ x) (hxy : x < y) (he : f x < f y) : ∃ z ∈ Ioo x y, 0 < deriv f z := by
  have h' := h.mono (show Icc x y ⊆ Ici (0:ℝ) from fun _ ht => hx.trans ht.1)
  obtain ⟨z,hz,hd⟩ := exists_deriv_eq_slope f hxy h'.continuousOn
    (h'.differentiableOn.mono Ioo_subset_Icc_self)
  exact ⟨z,hz,hd.symm ▸ div_pos (sub_pos.mpr he) (sub_pos.mpr hxy)⟩

namespace Regular

theorem derivative_mass (h : Regular K) (hd : a 1 ≠ 0 ∨ a 2 ≠ 0) :
    zeros (deriv (normalized K a)) (Ici 0) ≤ 1 := by
  rw [h.tilt_mass]
  by_cases he : a 2 = 0
  · rw [zeros_eq_zero (f := tilting K a) (S := Ici 0)
      (fun y _ => by simpa [tilting,he] using hd.resolve_right (not_not.mpr he))]
    exact zero_le
  apply zeros_one_of_deriv (h.tilt_analytic a) ordConnected_Ici
  intro y hy
  rw [h.tilt_deriv _ hy]
  exact mul_ne_zero he (h.bend_neg hy).ne

theorem two (h : Regular K) (ha : a ≠ 0) :
    zeros (combo K a) (Ici 0) ≤ 2 := by
  rw [h.combo_mass]
  by_cases hd : a 1 ≠ 0 ∨ a 2 ≠ 0
  · exact (rolle_mass (h.norm_analytic a) ordConnected_Ici).trans
      ((add_le_add (h.derivative_mass hd) le_rfl).trans_eq (by norm_num))
  push Not at hd
  rw [zeros_eq_zero (f := normalized K a) (S := Ici 0)
    (fun y _ => by simpa [normalized,hd.1,hd.2] using nonzero_coord ha hd.1 hd.2)]
  exact zero_le

theorem one (h : Regular K) (ha : a ≠ 0) (h₀ : a 0 = 0) :
    zeros (combo K a) (Ici 0) ≤ 1 := by
  have hd : a 1 ≠ 0 ∨ a 2 ≠ 0 := by
    by_contra! hn; exact nonzero_coord ha hn.1 hn.2 h₀
  rw [h.combo_mass]
  refine le_trans (rolle_extra (h.norm_analytic a) ordConnected_Ici ?_) (h.derivative_mass hd)
  intro y hy he
  obtain ⟨z,hz,hd⟩ := rolle_limit (h.norm_analytic a) (h.norm_limit a) hy (he.trans h₀.symm)
  exact ⟨z,le_trans hy hz.le,hz,hd⟩

theorem tilt_pos (h : Regular K) (hy : 0 ≤ y) :
    0 < deriv (normalized K a) y ↔ 0 < tilting K a y := by
  rw [h.norm_deriv _ hy,mul_pos_iff_of_pos_left (h.ratio_pos hy)]

theorem decreasing_tilt (h : Regular K) (hz : 0 ≤ a 2) :
    AntitoneOn (tilting K a) (Ici 0) := by
  have ha := h.tilt_analytic a
  apply antitoneOn_of_deriv_nonpos (convex_Ici _) ha.continuousOn
    (ha.differentiableOn.mono interior_subset)
  intro z h'
  have ht := interior_subset h'
  rw [h.tilt_deriv _ ht]
  exact mul_nonpos_of_nonneg_of_nonpos hz (h.bend_neg ht).le

theorem positive_one (h : Regular K) (hp : 0 < a 0) (hz : 0 ≤ a 2) :
    zeros (combo K a) (Ici 0) ≤ 1 := by
  have ha := h.norm_analytic a
  have hh (x : ℝ) (hx : x ∈ Ici (0:ℝ)) (he : normalized K a x = 0) :
      ∀ y ∈ Icc 0 x, 0 < deriv (normalized K a) y := by
    intro y hy
    obtain ⟨t,ht,ht'⟩ := ((eventually_gt_atTop x).and
      ((h.norm_limit a).eventually (lt_mem_nhds hp))).exists
    obtain ⟨z,hz',hd⟩ := derivative_between ha hx ht (he ▸ ht')
    have hn := le_trans hx hz'.1.le
    exact (h.tilt_pos hy.1).mpr (((h.tilt_pos hn).mp hd).trans_le
      (h.decreasing_tilt hz hy.1 hn (hy.2.trans hz'.1.le)))
  have hu (x : ℝ) (hx : x ∈ Ici (0:ℝ)) (y : ℝ) (hy : y ∈ Ici (0:ℝ))
      (he : normalized K a x = 0) (hf : normalized K a y = 0) (hxy : x < y) : False := by
    obtain ⟨z,hz',hd⟩ := exists_deriv_eq_zero hxy
      (ha.continuousOn.mono (ordConnected_Ici.out hx hy)) (he.trans hf.symm)
    exact (hh y hy hf z ⟨le_trans hx hz'.1.le,hz'.2.le⟩).ne' hd
  rw [h.combo_mass]
  exact zeros_one ha (fun x hx he => (hh x hx he x (right_mem_Icc.mpr hx)).ne')
    (fun x hx y hy he hf => le_antisymm (not_lt.mp (hu y hy x hx hf he))
      (not_lt.mp (hu x hx y hy he hf)))

end Regular

end
end SmalePugh.Proof.PF
end

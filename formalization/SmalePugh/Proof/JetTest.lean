module

public import SmalePugh.Proof.Coefficients
import Mathlib.Tactic.Linarith

/-!
# Nonvanishing of divided jets and detection of the extreme chart
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Cub
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Polynomial

theorem K_to_g {x : Chart} (hx : x.valid) (he : K x 5 = 0) : x 4 = 0 := by
  rw [K_five x hx.1,Complex.ofReal_eq_zero] at he
  linarith

theorem K_to_h {x : Chart} (hx : x.valid) (hg : x 4 = 0) (he : K x 6 = 0) :
    x 5 = 21*x 0^2*d₀ x/13 := by
  rw [K_six x hx.1 hg,Complex.ofReal_eq_zero] at he
  linarith

theorem K_to_extreme {x : Chart} (hx : x.valid) (hα : x 6 = 0) (hn : (x.P,x.Q) ≠ 0)
    (h : ∀ j ∈ Icc (5:ℕ) 8, K x j = 0) : x.extreme := by
  have hg := K_to_g hx (h 5 (by decide))
  have hh := K_to_h hx hg (h 6 (by decide))
  have hr : (x 2,x 3) ≠ 0 := by
    rintro he
    have hl : x 2 = 0 := congrArg Prod.fst he
    have hw : x 3 = 0 := congrArg Prod.snd he
    apply hn
    simp [Chart.P,Chart.Q,Chart.R,hg,hh,d₀,hl,hw,hα]
  have hk := h 8 (by decide)
  have hu : x 0 = 0 := by
    by_contra hu
    obtain ⟨hd,hk'⟩ := K_eight x hx.1 hg hh hu (h 7 (by decide)) hr
    rw [hk',Complex.ofReal_eq_zero] at hk
    have ho := obstruction_pos _ _ hr
    exact (show -32768*x 0^4*obstruction (x 2) (x 3) /
      (54800867226105*d₀ x) ≠ 0 by positivity) hk
  have hh' : x 5 = 0 := by simp [hh,hu]
  have hs : x 1^2 = 1 := by simpa only [hu,zero_pow two_ne_zero,zero_add] using hx.1
  rw [K_eight_axis x hx.1 hg hu hh',Complex.ofReal_eq_zero,hs,d₀] at hk
  have he : x 2^2 = 49*x 3^2 := by linarith
  have hl : x 2 ≠ 0 := by
    intro hl
    rw [hl] at he
    exact hr (Prod.ext hl (show x 3 = 0 by nlinarith))
  exact ⟨hu,hg,hh',he,lt_of_le_of_ne hx.2 (Ne.symm hl)⟩

theorem extreme_beta {x : Chart} (he : x.extreme) : x.beta = 0 := by
  simp [Chart.beta,he.1,he.2.1]

theorem extreme_last {x : Chart} (hx : x.valid) (he : x.extreme) :
    K x 9 = 0 ∧ K x 10 ≠ 0 := by
  obtain ⟨hu,hg,hh,hl,hp⟩ := he
  have hs : x 1^2 = 1 := by simpa only [hu,zero_pow two_ne_zero,zero_add] using hx.1
  have hn : x 1 ≠ 0 := by intro h; rw [h] at hs; norm_num at hs
  have hw : x 3 ≠ 0 := by intro h; rw [h] at hl; nlinarith
  rw [K_frame x 9,K_frame x 10,hu,hg,hh,K_ten _ _ _ hs,hl]
  have hne : 819*x 3^2-19*(49*x 3^2) ≠ 0 := by nlinarith [sq_pos_of_ne_zero hw]
  exact ⟨K_nine _ _ _ hs,Complex.ofReal_ne_zero.mpr (by positivity)⟩

theorem jetTest : JetTest := by
  intro x hx _ _ hα hn
  have hk (h : ∀ j ∈ Icc (5:ℕ) 8, K x j = 0) := K_to_extreme hx hα hn h
  refine ⟨?_,fun h => ⟨hk h,extreme_last hx (hk h)⟩⟩
  by_contra! h
  exact (extreme_last hx (hk (fun j hj => h j (Icc_subset_Icc_right (by decide) hj)))).2
    (h 10 (by decide))

end
end SmalePugh.Proof.Cub
end

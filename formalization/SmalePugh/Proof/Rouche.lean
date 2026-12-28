module

public import SmalePugh.Proof.Argument
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic.Linarith

/-!
# Rouché comparison by the principal logarithm of the boundary ratio
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section


open Metric
variable {f g : ℂ → ℂ} {c : ℂ} {R : ℝ}

theorem boundary_ratio {u v : ℂ} (h : ‖v - u‖ < ‖u‖) :
    u ≠ 0 ∧ v ≠ 0 ∧ v / u ∈ Complex.slitPlane := by
  have hu := norm_pos_iff.mp ((norm_nonneg _).trans_lt h)
  have hv : v ≠ 0 := by rintro rfl; simp at h
  have h' : ‖v/u - 1‖ < 1 := by
    rw [div_sub_one hu,norm_div,div_lt_one (norm_pos_iff.mpr hu)]
    exact h
  have h'' := (abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt h')).1
  rw [Complex.sub_re,Complex.one_re] at h''
  exact ⟨hu,hv,Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith))⟩

theorem equal_integrals (hR : 0 < R) (hf : AnalyticOnNhd ℂ f (closedBall c R))
    (hg : AnalyticOnNhd ℂ g (closedBall c R))
    (h : ∀ z ∈ sphere c R, ‖g z - f z‖ < ‖f z‖) :
    (∮ z in C(c,R), logDeriv g z) = ∮ z in C(c,R), logDeriv f z := by
  have hs z hz := boundary_ratio (h z hz)
  rw [← sub_eq_zero,← circleIntegral.integral_sub
    (integrable_logDeriv hR.le hg (fun z hz => (hs z hz).2.1))
    (integrable_logDeriv hR.le hf (fun z hz => (hs z hz).1))]
  apply circleIntegral.integral_eq_zero_of_hasDerivWithinAt (f := fun z => Complex.log ((g/f) z)) hR.le
  intro z hz
  have hd := (hf z (sphere_subset_closedBall hz)).differentiableAt
  have hd' := (hg z (sphere_subset_closedBall hz)).differentiableAt
  obtain ⟨hu,hv,he⟩ := hs z hz
  rw [← logDeriv_div z hv hu hd' hd]
  exact (((hd'.div hd hu).hasDerivAt).clog he).hasDerivWithinAt

theorem rouche : Rouche := by
  intro f g c R hR hf hg h
  have hn z hz := boundary_ratio (h z hz)
  have hn₁ z hz := (hn z hz).1
  have hn₂ z hz := (hn z hz).2.1
  have ht := finite_circle hR.le hf hn₁
  obtain ⟨n,hnf⟩ := ENat.ne_top_iff_exists.mp ht.ne
  obtain ⟨m,hng⟩ := ENat.ne_top_iff_exists.mp (finite_circle hR.le hg hn₂).ne
  have he := equal_integrals hR hf hg h
  rw [argument_disc hR hg hn₂ hng.symm,argument_disc hR hf hn₁ hnf.symm] at he
  have hn' : (m:ℂ) = n := mul_right_cancel₀ (by
    exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero) he
  exact ⟨hng.symm.trans ((congrArg Nat.cast (Nat.cast_injective hn')).trans hnf),ht⟩

end
end SmalePugh.Proof
end

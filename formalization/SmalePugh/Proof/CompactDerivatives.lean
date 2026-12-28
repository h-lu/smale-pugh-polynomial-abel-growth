module

public import SmalePugh.Proof.CompactError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Differentiating the error equation and bounding the second derivative
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.PF
open SmalePugh.Support
@[expose] public section

open Bern


def slope (G : ℝ → Vec) (x : ℝ) (i : Idx) := deriv (fun z => G z i) x

variable {E G : ℝ → Vec} {x : ℝ}

theorem dot_rate (h : Controlled E G) (hx : x ∈ Ioo (0:ℝ) 1) (i : Idx) :
    HasDerivAt (fun z => dot (A z i) (E z))
      (dot (A₁ x i) (E x) + dot (A x i) (G x)) x := by
  have H (j : Idx) := (A_deriv hx.2 i j).mul (h.rate x hx j)
  convert ((H 0).add (H 1)).add (H 2) using 1
  · rfl
  unfold dot; ring

theorem Controlled.second_rate (h : Controlled E G) (hx : x ∈ Ioo (0:ℝ) 1) (i : Idx) :
    HasDerivAt (fun z => G z i) (slope G x i) x ∧
    x*p x*slope G x i =
      dot (A₁ x i) (E x) + dot (A x i) (G x) - res₁ x i - (p x+x*p₁ x)*G x i := by
  have he : (fun z => z*p z*G z i) =ᶠ[𝓝 x]
      (fun z => dot (A z i) (E z)-res z i) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with z hz using h.equation z hz i
  have ht := (dot_rate h hx i).sub (res_deriv hx.2 i)
  have hp : 0 < x*p x := mul_pos hx.1 (lt_of_lt_of_le (by norm_num)
    (p_lower (Ioo_subset_Ico_self hx)))
  have hd := (hasDerivAt_id' x).mul (p_deriv hx.2)
  have hg : DifferentiableAt ℝ (fun z => G z i) x := by
    refine ((ht.div hd hp.ne').congr_of_eventuallyEq ?_).differentiableAt
    filter_upwards [he,hd.continuousAt.eventually_ne hp.ne'] with z hz hn
    exact (eq_div_iff hn).mpr ((mul_comm _ _).trans hz)
  refine ⟨hg.hasDerivAt,?_⟩
  have hh := (hd.mul hg.hasDerivAt).unique (ht.congr_of_eventuallyEq he)
  rw [one_mul,Pi.mul_apply] at hh
  unfold slope
  linarith

theorem Controlled.second (h : Controlled E G) (hx : x ∈ Ioo (0:ℝ) 1) (i : Idx) :
    |slope G x i| ≤ x^2/100000 := by
  have hx' := Ioo_subset_Ico_self hx
  have hp := p_lower hx'
  have hpx : 0 < p x := by linarith
  have hpos := mul_pos hx.1 hpx
  apply (mul_le_mul_iff_right₀ hpos).mp
  rw [← abs_of_pos hpos,← abs_mul,(h.second_rate hx i).2,abs_of_pos hpos]
  have ha : |A₁ x i 0|+|A₁ x i 1|+|A₁ x i 2| ≤ 3000000 := by
    linarith [A₁_bound hx' i 0,A₁_bound hx' i 1,A₁_bound hx' i 2]
  have hb : |(p x+x*p₁ x)*G x i| ≤ (p x+x*1000000)*(2*tol*x^3) := by
    rw [abs_mul]
    refine mul_le_mul ((abs_add_le _ _).trans ?_) (h.first hx i) (abs_nonneg _)
      (add_nonneg hpx.le (mul_nonneg hx.1.le (by norm_num)))
    rw [abs_of_pos hpx,abs_mul,abs_of_pos hx.1]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (p₁_bound hx') hx.1.le)
  refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add (dot_bound ha (h.close hx'))
      (dot_bound (row_le hx' i) (h.first hx)))) (res_bound hx' i).2)) hb).trans ?_)
  have h₃ := pow_nonneg hx.1.le 3
  unfold tol
  linarith [mul_le_mul_of_nonneg_right hp h₃,mul_le_mul_of_nonneg_right hx.2.le h₃]

end
end SmalePugh.Proof.PF
end

module

public import SmalePugh.Proof.CompactMinors
public import SmalePugh.Support.Wronskians
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Positivity

/-!
# Differentiating a regular integral on the fixed time segment
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.PF
open SmalePugh.Support
@[expose] public section

open Bern


open Cubic

abbrev seg := Icc (-1:ℝ) 1

theorem fixed_derivative {s : Set ℝ} {F G : ℝ → ℝ → ℝ} {x : ℝ}
    (hs : IsOpen s) (hx : x ∈ s)
    (hf : ContinuousOn (fun z : ℝ × ℝ => F z.1 z.2) (s ×ˢ seg))
    (hg : ContinuousOn (fun z : ℝ × ℝ => G z.1 z.2) (s ×ˢ seg))
    (hd : ∀ y ∈ s, ∀ t ∈ seg, HasDerivAt (fun z => F z t) (G y t) y) :
    HasDerivAt (fun z => ∫ t in (-1:ℝ)..1, F z t) (∫ t in (-1:ℝ)..1, G x t) x := by
  obtain ⟨K,hK,hxK,hsub⟩ := exists_compact_subset hs hx
  have h : K ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp hxK
  obtain ⟨C,hC⟩ := (hK.prod isCompact_Icc).exists_bound_of_continuousOn
    (hg.mono (prod_mono hsub Subset.rfl))
  have ht : uIcc (-1:ℝ) 1 = seg := uIcc_of_le (by norm_num)
  have hi : uIoc (-1:ℝ) 1 ⊆ seg := ht ▸ uIoc_subset_uIcc
  have hc {f : ℝ → ℝ → ℝ}
      (h' : ContinuousOn (fun z : ℝ × ℝ => f z.1 z.2) (s ×ˢ seg)) {y : ℝ} (hy : y ∈ s) :
      ContinuousOn (f y) seg :=
    h'.comp (continuous_const.prodMk continuous_id').continuousOn (fun _ hu => ⟨hy,hu⟩)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) (bound := fun _ => C) h ?_ ?_ ?_ ?_ intervalIntegrable_const ?_).2
  · filter_upwards [hs.mem_nhds hx] with y hy using
      ((hc hf hy).mono hi).aestronglyMeasurable measurableSet_uIoc
  · exact ((hc hf hx).mono ht.subset).intervalIntegrable
  · exact ((hc hg hx).mono hi).aestronglyMeasurable measurableSet_uIoc
  · exact Filter.Eventually.of_forall (fun t ht y hy => hC (y,t) ⟨hy,hi ht⟩)
  exact Filter.Eventually.of_forall (fun t ht y hy => hd y (hsub hy) t (hi ht))

theorem W_eval (t : ℝ) : W.eval t = (1-t^2)*(11*t^2-4*t+1) := by
  simp [W,U]

theorem W_bounds {t : ℝ} (ht : t ∈ seg) : 0 ≤ W.eval t ∧ W.eval t ≤ 16 := by
  rw [W_eval]
  have ht' : t^2 ≤ 1 := by nlinarith [ht.1,ht.2]
  have hq : 0 < 11*t^2 - 4*t + 1 := by nlinarith [sq_nonneg (11*t-2)]
  exact ⟨mul_nonneg (sub_nonneg.mpr ht') hq.le,mul_le_of_le_one_left hq.le
    (sub_le_self _ (sq_nonneg t)) |>.trans (by linarith [ht.1])⟩

theorem W_positive {t : ℝ} (ht : t ∈ Ioo (-1:ℝ) 1) : 0 < W.eval t := by
  rw [W_eval]
  exact mul_pos (by nlinarith [ht.1,ht.2]) (by nlinarith [sq_nonneg (11*t-2)])

def rad (x t : ℝ) := (1-x)^2+x*(2-x)*W.eval t/2

theorem rad_pos {x t : ℝ} (hx : x ∈ Ioo (-1/100:ℝ) 1) (ht : t ∈ seg) :
    0 < rad x t := by
  obtain ⟨h₁,h₂⟩ := W_bounds ht
  rcases le_total 0 x with hx'|hx'
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (sub_pos.mpr hx.2))
      (div_nonneg (mul_nonneg (mul_nonneg hx' (by linarith [hx.2])) h₁) (by norm_num))
  have he : -(1:ℝ)/10 ≤ x*(2-x) := by nlinarith [hx.1]
  unfold rad
  nlinarith [mul_le_mul_of_nonneg_right he h₁,sq_nonneg x]


end
end SmalePugh.Proof.PF
end

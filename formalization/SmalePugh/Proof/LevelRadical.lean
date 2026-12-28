module

public import SmalePugh.Proof.LevelDegree
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# Successive moments from the small-amplitude response
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Scales
open SmalePugh.Support
@[expose] public section


open Polynomial Real Support.Moments

abbrev seg := Icc (0:ℝ) 1

theorem fixed_derivative {s : Set ℝ} {F G : ℝ → ℝ → ℝ} {x : ℝ}
    (hs : IsOpen s) (hx : x ∈ s)
    (hf : ContinuousOn (fun z : ℝ × ℝ => F z.1 z.2) (s ×ˢ seg))
    (hg : ContinuousOn (fun z : ℝ × ℝ => G z.1 z.2) (s ×ˢ seg))
    (hd : ∀ y ∈ s, ∀ t ∈ seg, HasDerivAt (fun z => F z t) (G y t) y) :
    HasDerivAt (fun z => ∫ t in (0:ℝ)..1, F z t) (∫ t in (0:ℝ)..1, G x t) x := by
  obtain ⟨K,hK,hxK,hsub⟩ := exists_compact_subset hs hx
  have h : K ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp hxK
  obtain ⟨C,hC⟩ := (hK.prod isCompact_Icc).exists_bound_of_continuousOn
    (hg.mono (prod_mono hsub Subset.rfl))
  have ht : uIcc (0:ℝ) 1 = seg := uIcc_of_le (by norm_num)
  have hi : uIoc (0:ℝ) 1 ⊆ seg := ht ▸ uIoc_subset_uIcc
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


def density (H U : Polynomial ℝ) (t : ℝ) :=
  H.derivative.eval t * H.eval t ^ 3 * U.eval t

def response (H U : Polynomial ℝ) (z : ℝ) :=
  ∫ t in (0:ℝ)..1, density H U t / √(z+H.eval t ^ 2)

def term (H U : Polynomial ℝ) (j : ℕ) (u t : ℝ) :=
  density H U t * (H.eval t ^ 2)^j / √(1+u*H.eval t ^ 2)^(2*j+1)

def radInt (H U : Polynomial ℝ) (j : ℕ) (u : ℝ) :=
  ∫ t in (0:ℝ)..1, term H U j u t

def coeffD (j : ℕ) : ℝ := -((2:ℝ)*j+1)/2

variable {H U : Polynomial ℝ} {u t Z : ℝ}

theorem term_diff (h : 0 < 1+u*H.eval t ^ 2) (U : Polynomial ℝ) (j : ℕ) :
    HasDerivAt (fun x => term H U j x t) (coeffD j * term H U (j+1) u t) u := by
  have hp := sqrt_pos.mpr h
  have h₁ := (((hasDerivAt_id' u).mul_const (H.eval t ^ 2)).const_add 1).sqrt h.ne'
  have h₂ := (hasDerivAt_const u (density H U t * (H.eval t ^ 2)^j)).div
    (h₁.pow (2*j+1)) (pow_ne_zero _ hp.ne')
  apply h₂.congr_deriv
  simp only [term,Pi.pow_apply,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,Nat.cast_mul,
    Nat.cast_ofNat,coeffD,show 2*(j+1)+1 = 2*j+1+2 by omega,pow_add]
  field_simp
  ring

theorem radInt_diff (H U : Polynomial ℝ) (j : ℕ) (hu : -(1:ℝ)/2 < u)
    (hH : ∀ t ∈ seg, H.eval t ^ 2 ≤ 1) :
    HasDerivAt (radInt H U j) (coeffD j * radInt H U (j+1) u) u := by
  let s := Ioi (-(1:ℝ)/2)
  have h (x) (hx : x ∈ s) (t) (ht : t ∈ seg) : 0 < 1+x*H.eval t ^ 2 := by
    change -(1:ℝ)/2 < x at hx
    nlinarith [sq_nonneg (H.eval t),hH t ht]
  have hc (i : ℕ) : ContinuousOn (fun z : ℝ × ℝ => term H U i z.1 z.2) (s ×ˢ seg) := by
    unfold term density
    exact ContinuousOn.div (by fun_prop) (by fun_prop)
      (fun z hz => pow_ne_zero _ (sqrt_pos.mpr (h _ hz.1 _ hz.2)).ne')
  unfold radInt
  rw [← intervalIntegral.integral_const_mul]
  exact fixed_derivative (F := term H U j) (G := fun x t => coeffD j * term H U (j+1) x t)
    isOpen_Ioi hu (hc j) (continuousOn_const.mul (hc _))
    fun _ hx _ ht => term_diff (h _ hx _ ht) U j


theorem radInt_vanish (hH : ∀ t ∈ seg, H.eval t ^ 2 ≤ 1)
    (hr : ∀ z : ℝ, Z < z → response H U z = 0) (j : ℕ) :
    radInt H U j 0 = 0 := by
  have he : ∀ᶠ u in 𝓝[>] (0:ℝ), radInt H U j u = 0 := by
    induction j with
    | zero =>
      filter_upwards [self_mem_nhdsWithin,
        tendsto_inv_nhdsGT_zero.eventually (eventually_gt_atTop Z)] with u hu hz
      have hp : 0 < u := hu
      rw [← zero_div (√u),← hr u⁻¹ hz,response,← intervalIntegral.integral_div]
      apply intervalIntegral.integral_congr
      intro t _
      simp only [term,pow_zero,mul_one,mul_zero,zero_add,pow_one]
      rw [div_div,← sqrt_mul (by positivity)]
      congr 2
      field_simp
    | succ j ih =>
      filter_upwards [self_mem_nhdsWithin,eventually_eventually_nhdsWithin.mpr ih] with u hu he
      have hp : 0 < u := hu
      rw [nhdsWithin_eq_nhds.mpr (Ioi_mem_nhds hp)] at he
      have ha := (radInt_diff H U j (by linarith) hH).unique
        ((hasDerivAt_const u (0:ℝ)).congr_of_eventuallyEq he)
      exact (mul_eq_zero.mp ha).resolve_left
        (div_ne_zero (neg_ne_zero.mpr (show (2:ℝ)*j+1 ≠ 0 by positivity)) (by norm_num))
  have hd := (radInt_diff H U j (by norm_num : -(1:ℝ)/2 < 0) hH).continuousAt
  have ht : Tendsto (radInt H U j) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (he.mono fun _ h => h.symm)
  exact tendsto_nhds_unique (hd.tendsto.mono_left nhdsWithin_le_nhds) ht

theorem from_response {M : ℕ} (hU : ends 0 U)
    (hr : ∀ z : ℝ, Z < z → response (W M) U z = 0) (j : ℕ) :
    beta M (2*j+4) U.derivative = 0 := by
  let H := W M
  have hH (t) (ht : t ∈ seg) : H.eval t ^ 2 ≤ 1 := by
    simp only [H,W,eval_mul,eval_pow,eval_X,eval_sub,eval_one]
    exact pow_le_one₀ (mul_nonneg (pow_nonneg ht.1 _) (sub_nonneg.mpr ht.2))
      ((mul_le_of_le_one_right (pow_nonneg ht.1 _) (sub_le_self _ ht.1)).trans (pow_le_one₀ ht.1 ht.2))
  let f := fun t => H.eval t ^ (2*j+4)
  let g := fun t => ((2*j+4:ℕ):ℝ)*H.eval t ^ (2*j+3)*H.derivative.eval t
  have hg (t) : HasDerivAt f (g t) t := (H.hasDerivAt t).pow (2*j+4)
  have hk : (∫ t in (0:ℝ)..1, g t * U.eval t) =
      ((2*j+4:ℕ):ℝ) * radInt H U j 0 := by
    rw [radInt,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [g,term,density,pow_add,pow_mul,zero_mul,add_zero,sqrt_one,one_pow]
    ring
  have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun t _ => hg t)
    (fun t _ => U.hasDerivAt t) (a := 0) (b := 1)
    ((show Continuous g by unfold g; fun_prop).intervalIntegrable _ _)
    ((by fun_prop : Continuous (fun t => U.derivative.eval t)).intervalIntegrable _ _)
  rw [hU.1,hU.2,hk,radInt_vanish hH hr,mul_zero,mul_zero,mul_zero,sub_zero,sub_zero] at hi
  unfold beta
  simpa only [f,H,mul_comm] using hi


end
end SmalePugh.Proof.Scales
end

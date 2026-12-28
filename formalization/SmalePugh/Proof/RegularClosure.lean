module

public import SmalePugh.Proof.ThreeLevels
import Mathlib.Tactic.Linarith

/-!
# Recovery of genuine closed trajectories from regular matching zeros
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Match
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open scoped unitInterval ContDiff
open Polynomial


variable {k x y z r : ℝ} {q : Cubics}

theorem square_inj (hk : k ≠ 0) (hx : 0 < r*x) (hz : 0 < r*z)
    (he : square k x = square k z) : x = z := by
  have hx' := right_ne_zero_of_mul hx.ne'
  have hz' := right_ne_zero_of_mul hz.ne'
  have h : x^2 = z^2 := by
    rw [square,square,div_pow,div_pow] at he
    rw [div_eq_mul_inv (_ / _) 4,div_eq_mul_inv (_ / _) 4] at he
    exact ((div_eq_div_iff (pow_ne_zero 2 hx') (pow_ne_zero 2 hz')).mp
      (mul_right_cancel₀ (by norm_num : (4:ℝ)⁻¹ ≠ 0) he) |>.symm |>
        mul_left_cancel₀ (pow_ne_zero 2 hk))
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h|h
  · exact h
  rw [h,mul_neg] at hx
  linarith

theorem Shots.regular_iff (S : Shots k) (hy : 0 < y) :
    ∀ᶠ z in 𝓝 (base,y), k/z.2 ∈ realDomain (pair z.1) ∧
      (S.value z = 0 ↔ k/z.2 ∈ closed (pair z.1) (-1)) := by
  have h : ((base,k/y),(0:ℝ)) ∈ Segment.domain (abelFamily (d := 3)) Prod.snd 1 :=
    ⟨_,model_regular (Or.inr rfl) S.hk hy⟩
  have ht : ContinuousAt (fun z : Data => ((z.1,k/z.2),(0:ℝ))) (base,y) :=
    (continuousAt_fst.prodMk (continuousAt_const.div continuousAt_snd hy.ne')).prodMk
      continuousAt_const
  filter_upwards [regular_shots S.hk hy,
    ht.eventually (eventually_mem_set.mpr (Segment.analytic (abel_chart ℝ 3 1) h).1)]
      with ⟨q,t⟩ hz hr
  have hp : 0 < t := hz.1
  have hn := div_ne_zero S.ne hp.ne'
  have hd : k/t ∈ realDomain (pair q) := hz.2
  have he : 0 < k/(k/t) := by rwa [div_div_cancel₀ S.ne]
  refine ⟨hd,fun hm => ⟨hd,?_⟩,fun hc => ?_⟩
  · obtain ⟨w,hw⟩ := hr
    have hw' : Solves (pair q) 1 0 (k/t) w := hw
    have hv := rightShot_middle hd
    have hL : S.l (q,t) = path (pair q) (-1) (k/t) 0 := by
      simpa only [div_div_cancel₀ S.ne] using S.from_left hd he
    have hR := S.right.agrees (q,t) hp w hw'
    rw [value,hR,hL,sub_eq_zero] at hm
    have hm' := square_inj S.ne (solves_sign hw' hn right_mem_uIcc)
      (solves_sign (path_solves hd) hn (Icc_subset_uIcc (by constructor <;> norm_num))) hm
    have h₀ := reverse_solves hv
    rw [← hm'] at h₀
    exact (pathUniqueness ℝ _ _ _ _ _ _ h₀ (reverse_solves hw') right_mem_uIcc).trans hw'.1
  simpa only [div_div_cancel₀ S.ne] using S.zero hc he

theorem Shots.realizes_zero (S : Shots k) (v : Dir) (hy : 0 < y) :
    ∀ᶠ z in 𝓝 (pin v,y), z.1.2 ≠ 0 →
      k/z.2 ∈ realDomain (pair (coords z.1)) ∧
      (S.divided z.1 z.2 = 0 ↔ k/z.2 ∈ closed (pair (coords z.1)) (-1)) := by
  have ht : Tendsto (fun z : Point × ℝ => (coords z.1,z.2)) (𝓝 (pin v,y)) (𝓝 (base,y)) := by
    have hc := (coords_smooth.continuous.comp (continuous_fst (Y := ℝ))).prodMk continuous_snd
    simpa only [Function.comp_apply,coords_pin] using hc.tendsto (pin v,y)
  filter_upwards [ht.eventually (S.regular_iff hy),S.divided_eq v hy.le] with z h he hd
  refine ⟨h.1,Iff.trans ?_ h.2⟩
  change S.divided z.1 z.2 = 0 ↔ S.along z = 0
  rw [← mul_eq_zero_iff_left hd,he,mul_eq_zero_iff_left S.ne]

end
end SmalePugh.Proof.Match
end

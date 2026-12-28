module

public import SmalePugh.Proof.MixtureJets
import Mathlib.Tactic.Linarith

/-!
# Seven low cancellations force the extreme direction and exact limiting order eight
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Cub
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Polynomial

structure LastDirection (y : Bundle) : Prop where
  extreme : y.1.extreme
  zero6 : y.1 6 = 0
  zero7 : y.1 7 = 0
  zero8 : y.1 8 = 0
  b : y.2 0 = 0
  a : y.2 1 = 0
  alpha : y.2 2 = 0
  beta : y.2 3 ≠ 0

theorem normalized_nonzero {p : Pair} (hn : Normalized p) : p ≠ 0 := by
  rintro rfl
  have h := (coeff_zero (0 : Polynomial ℝ)).mpr rfl
  norm_num [Normalized,scale,h] at hn

theorem mix_last {y : Bundle} (hb : y.2 0 = 0) (ha : y.2 1 = 0) (hα : y.2 2 = 0)
    (j : ℕ) : tay (mix y) 0 j = y.2 3 * K y.1 (j+2) := by
  have he : mix y = fun z => (y.2 3:ℂ)*I₂ y.1 z := by
    funext z; simp [mix,tailMix,hb,ha,hα]
  rw [he,tay_mul (I₂_family _).slice,K,Nat.add_sub_cancel]

theorem high_direction {y : Bundle} (hy : Admissible y)
    (ho : 7 ≤ analyticOrderAt (mix y) 0) : LastDirection y := by
  have hv := (order_iff (j := 7) (mix_family y).slice).mp ho
  have hb : y.2 0 = 0 := by
    have h := hv 0 (by decide)
    rw [hy.constant,Complex.ofReal_eq_zero] at h
    linarith
  have ha : y.2 1 = 0 := by
    have h := hv 1 (by decide)
    rw [hy.first,Complex.ofReal_eq_zero,hb] at h
    linarith
  have hα : y.2 2 = 0 := by
    have h := hv 2 (by decide)
    have he : mix y = tailMix y := by funext z; simp [mix,hb,ha]
    rw [he,hy.second,Complex.ofReal_eq_zero] at h
    linarith
  have hβ : y.2 3 ≠ 0 := by
    intro h
    have hone := hy.one
    norm_num [gauge,hb,ha,hα,h] at hone
  have h6 : y.1 6 = 0 := by
    have h := hy.cross
    rw [hα,mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_right hβ
  have h7 : y.1 7 = 0 := by rw [hy.meanA,ha,mul_zero]
  have h8 : y.1 8 = 0 := by rw [hy.meanB,hb,mul_zero]
  have hn : (y.1.P,y.1.Q) ≠ 0 := by
    intro h
    have hp : y.1.P = 0 := congrArg Prod.fst h
    have hq : y.1.Q = 0 := congrArg Prod.snd h
    apply normalized_nonzero hy.normalized
    simp [Chart.data,fromPQ,hp,hq,h7,h8]
  refine ⟨K_to_extreme hy.valid h6 hn ?_,h6,h7,h8,hb,ha,hα,hβ⟩
  rintro j ⟨hl,hr⟩
  have h := hv (j-2) (by omega)
  rw [mix_last hb ha hα,Nat.sub_add_cancel (by omega : 2 ≤ j)] at h
  exact (mul_eq_zero.mp h).resolve_left (Complex.ofReal_ne_zero.mpr hβ)

theorem high_eight {y : Bundle} (hy : Admissible y) (ho : 7 ≤ analyticOrderAt (mix y) 0) :
    analyticOrderAt (mix y) 0 = 8 := by
  have he := high_direction hy ho
  obtain ⟨h9,h10⟩ := extreme_last hy.valid he.extreme
  apply (order_eq_iff (j := 8) (mix_family y).slice).mpr
  constructor
  · intro k hk
    by_cases h : k < 7
    · exact (order_iff (j := 7) (mix_family y).slice).mp ho k h
    rw [show k = 7 by omega,mix_last he.b he.a he.alpha,h9,mul_zero]
  · rw [mix_last he.b he.a he.alpha]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr he.beta) h10

theorem mix_bound {y : Bundle} (hy : Admissible y) : analyticOrderAt (mix y) 0 ≤ 8 := by
  by_cases h : 7 ≤ analyticOrderAt (mix y) 0
  · exact (high_eight hy h).le
  exact (le_of_not_ge h).trans (by decide)

end
end SmalePugh.Proof.Cub
end

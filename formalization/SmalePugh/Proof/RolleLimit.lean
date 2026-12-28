module

public import SmalePugh.Proof.RolleMass
import Mathlib.Tactic.Linarith

/-!
# The extra critical point at a limiting horizontal level
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section


variable {f g : ℝ → ℝ} {S : Set ℝ} {a b : ℝ}

theorem mono_lt_limit (hm : StrictMonoOn f (Ici a)) (ht : Tendsto f atTop (𝓝 b)) :
    f a < b := by
  have hn : a < a+1 := lt_add_one _
  refine (hm le_rfl hn.le hn).trans_le (ge_of_tendsto ht ?_)
  filter_upwards [eventually_ge_atTop (a+1)] with y hy using hm.monotoneOn hn.le (hn.le.trans hy) hy

theorem anti_gt_limit (hm : StrictAntiOn f (Ici a)) (ht : Tendsto f atTop (𝓝 b)) :
    b < f a := by
  have hn : a < a+1 := lt_add_one _
  refine lt_of_le_of_lt (le_of_tendsto ht ?_) (hm le_rfl hn.le hn)
  filter_upwards [eventually_ge_atTop (a+1)] with y hy using hm.antitoneOn hn.le (hn.le.trans hy) hy

theorem mono_if_positive (hc : ContinuousOn f (Ici a)) (hp : ∀ y > a, 0 < deriv f y) :
    StrictMonoOn f (Ici a) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) hc
  rw [interior_Ici]; exact hp

theorem anti_if_negative (hc : ContinuousOn f (Ici a)) (hn : ∀ y > a, deriv f y < 0) :
    StrictAntiOn f (Ici a) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici _) hc
  rw [interior_Ici]; exact hn

theorem constant_sign (hs : IsPreconnected S) (hc : ContinuousOn f S)
    (hn : ∀ x ∈ S, f x ≠ 0) : (∀ x ∈ S, 0 < f x) ∨ (∀ x ∈ S, f x < 0) := by
  by_contra! h
  obtain ⟨⟨x,hx,h₁⟩,y,hy,h₂⟩ := h
  obtain ⟨z,hz,he⟩ := hs.intermediate_value hx hy hc ⟨h₁,h₂⟩
  exact hn z hz he

theorem rolle_limit {x : ℝ} (ha : AnalyticOnNhd ℝ f (Ici a))
    (ht : Tendsto f atTop (𝓝 b)) (hx : a ≤ x) (he : f x = b) :
    ∃ y > x, deriv f y = 0 := by
  have h : AnalyticOnNhd ℝ f (Ici x) := ha.mono (Ici_subset_Ici.mpr hx)
  by_contra! hn
  rcases constant_sign isPreconnected_Ioi (h.deriv.continuousOn.mono Ioi_subset_Ici_self) hn with hp|hp
  · exact (mono_lt_limit (mono_if_positive h.continuousOn hp) ht).ne he
  exact (anti_gt_limit (anti_if_negative h.continuousOn hp) ht).ne he.symm

theorem zeros_one (ha : AnalyticOnNhd ℝ f S)
    (hs : ∀ x ∈ S, f x = 0 → deriv f x ≠ 0)
    (hu : ∀ x ∈ S, ∀ y ∈ S, f x = 0 → f y = 0 → x = y) : zeros f S ≤ 1 := by
  by_cases h : ∃ x ∈ S, f x = 0
  · obtain ⟨x,hx,he⟩ := h
    rw [zeros_on (singleton_subset_iff.mpr hx) (fun y hy h' => hu y hy x hx h' he),
      zeros_single,(ha _ hx).analyticOrderAt_eq_one_of_zero_deriv_ne_zero he (hs _ hx he)]
  push Not at h
  rw [zeros_eq_zero h]; exact zero_le

theorem zeros_one_of_deriv (ha : AnalyticOnNhd ℝ f S) (hs : OrdConnected S)
    (hd : ∀ x ∈ S, deriv f x ≠ 0) : zeros f S ≤ 1 := by
  simpa only [zeros_eq_zero hd,zero_add] using rolle_mass ha hs

theorem zeros_factor {h : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f S)
    (hg : AnalyticOnNhd ℝ g S) (hn : ∀ x ∈ S, g x ≠ 0)
    (he : ∀ x ∈ S, h =ᶠ[𝓝 x] g*f) : zeros h S = zeros f S := by
  apply tsum_congr
  rintro ⟨x,hx⟩
  exact (analyticOrderAt_congr (he x hx)).trans
    ((analyticOrderAt_mul (hg x hx) (hf x hx)).trans (by
      rw [(hg _ hx).analyticOrderAt_eq_zero.mpr (hn _ hx),zero_add]))

end
end SmalePugh.Proof
end

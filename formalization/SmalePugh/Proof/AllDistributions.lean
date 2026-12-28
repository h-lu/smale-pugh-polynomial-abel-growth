module

public import SmalePugh.Proof.SignPatterns
import Mathlib.Tactic.Linarith

/-!
# All prescribed rational sign distributions, at the base and after normalization
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Weight
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Cub Inverse Polynomial
open scoped ContDiff


theorem rational_near (i j : ℕ) (h : i+j ≤ 8) {V : Set Cubics} (hV : V ∈ 𝓝 base) :
    ∃ u ∈ V, RationalCubics (pair u) ∧ Realizes (pair u) (-1) i j := by
  obtain ⟨p,S,hp,hi,hj⟩ := Factors.patterns i j h
  obtain ⟨a,ha,hr,⟨u,hu⟩,_⟩ := hp.transfer hV one_pos
  exact ⟨vec a.pair,ha,by rw [pair_vec (adapt_degree a)]; exact ⟨hr,hu.realizes hi hj⟩⟩

theorem unit_realizes {p : Pair} {i j : ℕ} (h : Realizes p (-1) i j) :
    Realizes (unitPair p) 0 i j := by
  simpa only [Realizes,Split,signed,count,unit_isolated,unit_closed,unit_hyperbolic] using h

theorem unit_rational_split (i j : ℕ) (h : i+j ≤ 8) :
    ∃ p : Pair, RationalCubics p ∧ Realizes p 0 i j := by
  obtain ⟨v,_,hv,he⟩ := rational_near i j h univ_mem
  exact ⟨_,(unit_rational _).mpr hv,unit_realizes he⟩

theorem simple_near_scale {p : Pair} {S : Set ℝ} {u : ℝ → ℝ} (hc : Copy p S u)
    {s ε : ℝ} (hs : 0 < s) (hb : ∀ r ∈ realZeros p, |s*r| < ε) (σ : ℝ) :
    (simpleNear (rescale s p) σ ε).encard = signed p (-1) σ := by
  apply scale_encard hs.ne'
  intro x
  simp only [simpleNear,mem_ofPred_eq,noncenter_isolated hc.nc]
  have he : 0 < σ*(s*x) ↔ 0 < σ*x := by rw [mul_left_comm,mul_pos_iff_of_pos_left hs]
  rw [he]
  by_cases hn : x = 0
  · simp [hn]
  rw [closed_deflated hn]
  constructor
  · rintro ⟨hd,hσ,_,hv,_⟩
    have hm : x ∈ realDomain p := (rescale_domain hs.ne').mp hd
    have ho : D (rescale s p) (s*x) = D p x/s := rescale_deflated hs.ne' hm
    rw [ho,div_eq_zero_iff,or_iff_left hs.ne'] at hv
    exact ⟨⟨hm,hv⟩,hσ⟩
  rintro ⟨hr,hσ⟩
  obtain ⟨h₁,h₂⟩ := dilate_order hs.ne' hr.1
  refine ⟨h₁,hσ,hb _ hr,?_,h₂.trans (hc.simple _ hr)⟩
  rw [show D (rescale s p) (s*x) = D p x/s from rescale_deflated hs.ne' hr.1,
    show D p x = 0 from hr.2,zero_div]

theorem normalized_split (i j : ℕ) (h : i+j ≤ 8) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Pair, NormalizedNoncenter p ∧ (simpleNear p 1 ε).encard = i ∧
      (simpleNear p (-1) ε).encard = j := by
  obtain ⟨p,S,hp,hi,hj⟩ := Factors.patterns i j h
  obtain ⟨a,_,_,⟨u,hu⟩,hb⟩ := hp.transfer univ_mem hε
  have hs := scale_pos (noncenter_ne hu.nc)
  exact ⟨_,normalized (adapt_degree _) hu.nc,
    (simple_near_scale hu hs hb 1).trans ((hu.signed 1).trans hi),
    (simple_near_scale hu hs hb (-1)).trans ((hu.signed (-1)).trans hj)⟩

theorem local_cubic :
    ∃ ρ : ℝ, 0 < ρ ∧
      (∀ p : Pair, NormalizedNoncenter p →
        Extension p ρ ∧ zeros (DC p) (disc ρ) ≤ 8 ∧
        (∀ r ∈ realZeros p, r ≠ 0 → |r| ≤ ρ → analyticOrderAt (D p) r ≤ 7) ∧
        (7 ≤ zeros (DC p) (disc ρ) → zeros (DC p) (joined p ρ) ≤ 8)) ∧
      (∀ k : ℕ, k ≤ 8 → ∀ ε : ℝ, 0 < ε → ε ≤ ρ →
        ∃ p : Pair, NormalizedNoncenter p ∧ (simpleNear p 1 ε).encard = ↑k ∧
          (simpleNear p (-1) ε).encard = ↑(8-k)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ p : Pair, NormalizedNoncenter p ∧
        ∃ r ∈ realZeros p, r ≠ 0 ∧ |r| < ε ∧ analyticOrderAt (D p) r = 7) := by
  obtain ⟨ρ,hρ,h₇,h₈,hJ⟩ := (eventually_mem_nhdsWithin.and
    (seventh_bound.and (common_disc.and (eventually_nhdsWithin_of_eventually_nhds joint_local)))).exists
  exact ⟨ρ,hρ,fun p hp => ⟨(h₈ p hp).1,(h₈ p hp).2,h₇ p hp,hJ hρ p hp⟩,
    fun k hk _ hε _ => normalized_split k (8-k) (by omega) hε,seven_attain⟩

end
end SmalePugh.Proof.Weight
end

module

public import SmalePugh.Proof.RegularClosure
import Mathlib.Tactic.Linarith

/-!
# Two exterior brackets on each sign for the same coefficients
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Match
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open scoped ContDiff
open Polynomial


open PF
variable {k a b c δ : ℝ} {u : Vec}

def bracketRoots (k a b c : ℝ) (q : Pair) :=
  ¬Center q (-1) ∧ ∃ x ∈ Ioo a b, ∃ y ∈ Ioo b c, k/x ∈ realZeros q ∧ k/y ∈ realZeros q

theorem Shots.brackets (S : Shots k) (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (h₁ : level u a = 1) (h₂ : level u b = -1) (h₃ : level u c = 1) :
    ∀ᶠ p in 𝓝 (pin (0,u)), p.2 ≠ 0 → bracketRoots k a b c (pair (coords p)) := by
  let v : Dir := (0,u)
  have hl (x : ℝ) (hx : 0 < x) : Tendsto (fun p => S.divided p x) (𝓝 (pin v)) (𝓝 (level u x)) := by
    have ht := (S.divided_analytic v hx.le).curry_left.continuousAt.tendsto
    simpa only [Function.uncurry,S.outer v hx.le,show v.1 = 0 from rfl,mul_zero,zero_add] using ht
  have he : ∀ᶠ p in 𝓝 (pin v), ∀ y ∈ Icc a c, p.2 ≠ 0 →
      k/y ∈ realDomain (pair (coords p)) ∧
      (S.divided p y = 0 ↔ k/y ∈ closed (pair (coords p)) (-1)) :=
    compact_uniform isCompact_Icc (fun _ hy => S.realizes_zero v (ha.trans_le hy.1))
  have hf := analytic_uniform (isCompact_Icc (a := a) (b := c))
    (fun _ hx => S.divided_analytic v (ha.le.trans hx.1))
  filter_upwards [he,hf,(hl a ha).eventually (lt_mem_nhds (by rw [h₁]; exact one_pos)),
    (hl b (ha.trans hab)).eventually (gt_mem_nhds (by rw [h₂]; exact neg_one_lt_zero)),
    (hl c (ha.trans (hab.trans hbc))).eventually (lt_mem_nhds (by rw [h₃]; exact one_pos))]
    with p hp hc hp₁ hp₂ hp₃ hd
  have hn : ¬Center (pair (coords p)) (-1) := by
    intro h
    obtain ⟨hr,hw⟩ := hp a (left_mem_Icc.mpr (hab.trans hbc).le) hd
    exact (ne_of_gt hp₁) (hw.mpr ((center_iff_eq.mp h).symm ▸ hr))
  obtain ⟨x,hx,hx'⟩ := bracket_zero (F := S.divided p) (I := (a,b)) ⟨hab,
    hc.continuousOn.mono (Icc_subset_Icc_right hbc.le),mul_neg_of_pos_of_neg hp₁ hp₂⟩
  obtain ⟨y,hy,hy'⟩ := bracket_zero (F := S.divided p) (I := (b,c)) ⟨hbc,
    hc.continuousOn.mono (Icc_subset_Icc_left hab.le),mul_neg_of_neg_of_pos hp₂ hp₃⟩
  have hr (t) (ht : t ∈ Icc a c) (ht' : S.divided p t = 0) : k/t ∈ realZeros (pair (coords p)) :=
    (closed_deflated (div_ne_zero S.ne (ha.trans_le ht.1).ne')).mp ((hp _ ht hd).2.mp ht')
  exact ⟨hn,x,hx,y,hy,hr x ⟨hx.1.le,hx.2.le.trans hbc.le⟩ hx',
    hr y ⟨hab.le.trans hy.1.le,hy.2.le⟩ hy'⟩

theorem both_brackets (S : Shots k) (R : Shots (-k)) {U : Set Cubics} (hU : U ∈ 𝓝 base)
    (hδ : 0 < δ) :
    ∃ q ∈ U, ∃ a b c, 0 < a ∧ a < b ∧ b < c ∧ c < δ ∧
      bracketRoots k a b c (pair q) ∧ bracketRoots (-k) a b c (pair q) := by
  obtain ⟨v,a,b,c,ha,hb,hc,hd,h₁,h₂,h₃⟩ := three_levels hδ
  have ht : Tendsto (fun s => ((Cubic.origin,(0,v)),s)) (𝓝[>] (0:ℝ)) (𝓝 (pin (0,v))) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)
  have hq : Tendsto coords (𝓝 (pin (0,v))) (𝓝 base) := by
    simpa using coords_smooth.continuous.tendsto (pin (0,v))
  obtain ⟨s,hs,hu,hx,hy⟩ := (eventually_mem_nhdsWithin.and (ht.eventually
    ((hq.eventually (eventually_mem_set.mpr hU)).and
      ((S.brackets ha hb hc h₁ h₂ h₃).and (R.brackets ha hb hc h₁ h₂ h₃))))).exists
  exact ⟨_,hu,a,b,c,ha,hb,hc,hd,hx (ne_of_gt hs),hy (ne_of_gt hs)⟩

end
end SmalePugh.Proof.Match
end

module

public import SmalePugh.Proof.CompactDivision
import Mathlib.Tactic.Linarith

/-!
# Shrinking discs and a uniform radius for normalized cubics
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Cub
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Polynomial

open Metric

theorem diagonal_eventually {S : Type} {l : Filter S} [l.IsCountablyGenerated] [l.NeBot]
    {p : S → ℕ → Prop} (h : ∀ᶠ x in l, ∀ᶠ n in atTop, p x n) :
    ∃ r : ℕ → S, Tendsto r atTop l ∧ ∀ᶠ n in atTop, p (r n) n := by
  classical
  obtain ⟨s,hs,he⟩ := frequently_iff_seq_forall.mp h.frequently
  let k := fun n : ℕ => Nat.findGreatest (fun j => p (s j) n) n
  have hk : Tendsto k atTop atTop := by
    apply Filter.tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop b,he b] with n hn hp
    exact Nat.le_findGreatest (P := fun j => p (s j) n) hn hp
  exact ⟨s ∘ k,hs.comp hk,(he 0).mono fun n hn =>
    Nat.findGreatest_spec (P := fun j => p (s j) n) (Nat.zero_le n) hn⟩

theorem small_shots : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ p, NormalizedNoncenter p → ShotDisc p r := by
  obtain ⟨ρ,hρ,hu⟩ := uniform_shots 1
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hρ)] with r hr p hp
  exact (hu _ hp.1 (normalized_vec hp.1 hp.2.1)).mono (le_of_lt hr)

theorem divided_mass {p : Pair} {c : ℂ} {r : ℝ} (hc : c ≠ 0) (he : Extension p r) :
    zeros (fun z => DC p z / c) (disc r) = zeros (DC p) (disc r) := by
  apply tsum_congr
  intro z
  have ha : AnalyticAt ℂ (DC p) z.val := he.2.2.1 _ (Or.inl z.property)
  simp only [div_eq_mul_inv]
  exact (analyticOrderAt_mul_const ha c⁻¹).trans (ite_eq_right (inv_ne_zero hc))

theorem stable_mass {p : ℕ → Pair} {u : ℕ → Chart} {R : ℝ} {G : ℂ → ℂ}
    (hp : ∀ n, NormalizedNoncenter (p n))
    (hu : ∀ n, (u n).valid ∧ (u n).data = p n ∧ 0 < (u n).delta)
    (hg : LimitOn R (dividedBy DC u) G) (ho : analyticOrderAt G 0 ≤ 8) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop, Extension (p n) r ∧
      zeros (DC (p n)) (disc r) = analyticOrderAt G 0 := by
  filter_upwards [small_shots,stableOrder R _ _ hg (ho.trans_lt (by decide))] with r hr hn
  filter_upwards [hn.2] with n hs
  have he := (hr _ (hp n)).1
  refine ⟨he,?_⟩
  have h := hs.1
  change zeros (fun z => DC (u n).data z / ((u n).delta:ℂ)) (disc r) = _ at h
  rw [(hu n).2.1] at h
  rwa [divided_mass (Complex.ofReal_ne_zero.mpr (hu n).2.2.ne') he] at h

theorem stable_upper {p : ℕ → Pair} {k : ℕ} {a : ENat} (hs : Shrinking p k)
    (h : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop, Extension (p n) r ∧
      zeros (DC (p n)) (disc r) = a) : k ≤ a := by
  obtain ⟨s,ht,he⟩ := hs
  obtain ⟨r,hr,hp⟩ := (h.and (eventually_mem_set.mpr self_mem_nhdsWithin)).exists
  obtain ⟨n,hn,hm,hle⟩ := (hr.and (he.and
    ((tendsto_nhds_of_tendsto_nhdsWithin ht).eventually (gt_mem_nhds hp)))).exists
  exact hm.2.trans ((zeros_mono _ (closedBall_subset_closedBall (le_of_lt hle))).trans hn.2.le)

theorem common_disc : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ p, NormalizedNoncenter p →
    Extension p r ∧ zeros (DC p) (disc r) ≤ 8 := by
  by_contra h
  obtain ⟨s,ht,hs⟩ := frequently_iff_seq_forall.mp (not_eventually.mp h)
  push Not at hs
  choose p hp he using hs
  obtain ⟨l,u,x,F,G,R,hl,hu,_,_,_,_,hg,_,hb⟩ := compactDivision p hp
  have hk := stable_mass (p := p ∘ l) (fun i => hp _) hu hg hb
  obtain ⟨r,hr,hr'⟩ := (hk.and (eventually_mem_set.mpr self_mem_nhdsWithin)).exists
  obtain ⟨n,hn,hs'⟩ := (hr.and ((tendsto_nhds_of_tendsto_nhdsWithin ht).comp
    hl.tendsto_atTop |>.eventually (gt_mem_nhds hr'))).exists
  have h₁ := extension_mono (le_of_lt hs') hn.1
  have h₂ := (zeros_mono (DC (p (l n))) (closedBall_subset_closedBall (le_of_lt hs'))).trans
    (hn.2.le.trans hb)
  exact (not_lt.mpr h₂) (he (l n) h₁)

end
end SmalePugh.Proof.Cub
end

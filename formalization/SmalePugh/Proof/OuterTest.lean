module

public import SmalePugh.Proof.CorrectionLaw
import Mathlib.Tactic.Linarith

/-!
# Compactness tests at a shrinking site and on its two tails
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Gaps
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Kinetics Real

abbrev pointFilter := 𝓝[>] (0:ℝ)

variable {α : Type} {l : Filter α} {c : ℝ} {u : Ultrafilter α}

theorem compact_limit {f : α → ℝ} {S : Set ℝ} (hS : IsCompact S)
    (hf : ∀ᶠ i in (u : Filter α), f i ∈ S) :
    ∃ t ∈ S, Tendsto f (u : Filter α) (𝓝 t) := by
  have hm : (u.map f : Filter ℝ) ≤ 𝓟 S := le_principal_iff.mpr (Ultrafilter.mem_map.mpr hf)
  simpa only [Ultrafilter.coe_map,Tendsto] using hS.ultrafilter_le_nhds _ hm

theorem ratio_limit {x y : α → ℝ} (hx : ∀ᶠ i in (u : Filter α), 0 < x i ∧ 0 < y i) :
    ∃ t ∈ unitSeg, Tendsto (fun i => x i/(x i+y i)) (u : Filter α) (𝓝 t) ∧
      Tendsto (fun i => y i/(x i+y i)) (u : Filter α) (𝓝 (1-t)) := by
  have hh : ∀ᶠ i in (u : Filter α), x i/(x i+y i) ∈ unitSeg := by
    filter_upwards [hx] with i hi
    exact ⟨div_nonneg hi.1.le (add_pos hi.1 hi.2).le,
      (div_le_one (add_pos hi.1 hi.2)).mpr (le_add_of_nonneg_right hi.2.le)⟩
  obtain ⟨t,ht,he⟩ := compact_limit isCompact_Icc hh
  refine ⟨t,ht,he,(he.const_sub 1).congr' ?_⟩
  filter_upwards [hx] with i hi
  rw [sub_eq_iff_eq_add,← add_div,add_comm (y i),div_self (add_pos hi.1 hi.2).ne']

def extreme (c : ℝ) : Filter (ℝ × ℝ) :=
  approach c ⊓ comap (fun z : ℝ × ℝ => |zoom c z.1 z.2|) atTop

theorem from_extreme {P : ℝ × ℝ → Prop} (he : ∀ᶠ z in extreme c, P z) :
    ∃ T : ℝ, ∀ᶠ z in approach c, T ≤ |zoom c z.1 z.2| → P z := by
  obtain ⟨s,hs,t,ht,h⟩ := mem_inf_iff_superset.mp he
  obtain ⟨v,hv,hv'⟩ := mem_comap.mp ht
  obtain ⟨T,hT⟩ := mem_atTop_sets.mp hv
  exact ⟨T,(eventually_mem_set.mpr hs).mono fun _ hz hu => h ⟨hz,hv' (hT _ hu)⟩⟩

structure Outer (l : Filter α) (δ r : α → ℝ) : Prop where
  small : Tendsto δ l pointFilter
  near : Tendsto r l (𝓝 0)
  nonzero : ∀ᶠ i in l, r i ≠ 0
  ratio : Tendsto (fun i => δ i / r i) l (𝓝 0)

theorem extreme_outer : Outer (extreme c) Prod.fst (fun z => z.2-c) := by
  have hu : extreme c ≤ approach c := inf_le_left
  have hv : Tendsto (fun z : ℝ × ℝ => |zoom c z.1 z.2|) (extreme c) atTop :=
    tendsto_comap.mono_left inf_le_right
  have he := ((local_time c).mono_left hu).sub_const c
  rw [sub_self] at he
  refine ⟨tendsto_fst.mono_left hu,he,?_,(tendsto_zero_iff_abs_tendsto_zero _).mpr ?_⟩
  · filter_upwards [hv.eventually (eventually_gt_atTop 0)] with z hz
    exact fun h => by simp [zoom,h] at hz
  simpa only [Pi.inv_def,Function.comp_def,zoom,← abs_inv,inv_div] using hv.inv_tendsto_atTop

theorem extreme_test {P : ℝ → ℝ → Prop}
    (h : ∀ (u : Ultrafilter (ℝ × ℝ)) (δ r : ℝ × ℝ → ℝ), Outer u δ r →
      ∀ᶠ i in (u : Filter (ℝ × ℝ)), P (δ i) (r i)) :
    ∀ᶠ z in extreme c, P z.1 (z.2-c) := by
  apply mem_iff_ultrafilter.mpr
  intro u hu
  have he := extreme_outer (c := c)
  exact h u _ _ ⟨he.small.mono_left hu,he.near.mono_left hu,he.nonzero.filter_mono hu,
    he.ratio.mono_left hu⟩

theorem split_zoom {P : ℝ → ℝ → Prop}
    (ht : ∀ᶠ z in extreme c, P z.1 z.2)
    (hi : ∀ v, ∀ᶠ z in approach v, P z.1 (readAt c z.1 z.2)) :
    ∀ᶠ z in approach c, P z.1 z.2 := by
  obtain ⟨T,hT⟩ := from_extreme ht
  have hv : ∀ᶠ d in pointFilter, ∀ v ∈ Icc (-T) T, P d (readAt c d v) :=
    filter_uniform isCompact_Icc (fun v _ => hi v)
  filter_upwards [hT,tendsto_fst.eventually hv,pos_param c] with z hz hu hd
  rcases le_total T |zoom c z.1 z.2| with h|h
  · exact hz h
  simpa only [read_zoom _ _ hd.ne'] using hu _ (abs_le.mp h)

end
end SmalePugh.Proof.Gaps
end

module

public import SmalePugh.Proof.LocalRoots
public import SmalePugh.Proof.Circuits
public import SmalePugh.Proof.Transverse
import Mathlib.Tactic.Linarith

/-!
# Interior continuation of simple zeros and compact interval bounds
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section


open Metric
variable {g : ℝ → ℝ} {y : ℝ} {V : Set ℝ}

theorem simple_interval (ha : AnalyticAt ℝ g y) (ho : analyticOrderAt g y = 1) (hV : V ∈ 𝓝 y) :
    ∃ a b : ℝ, a < y ∧ y < b ∧ Icc a b ⊆ V ∧ g a * g b < 0 := by
  obtain ⟨q,hq,hq',he⟩ := (ha.analyticOrderAt_eq_natCast (n := 1)).mp (by simpa using ho)
  have hp := (hq.continuousAt.tendsto.mul_const (q y)).eventually (lt_mem_nhds
    (mul_self_pos.mpr hq'))
  obtain ⟨a,b,ha',hb',h⟩ := small_interval (inter_mem hV (he.and hp))
  have hl := (h (left_mem_Icc.mpr (ha'.trans hb').le)).2
  have hr := (h (right_mem_Icc.mpr (ha'.trans hb').le)).2
  refine ⟨a,b,ha',hb',fun t ht => (h ht).1,?_⟩
  have hq'' : 0 < q a * q b := by
    have ht := mul_pos hl.2 hr.2
    change 0 < q a * q y * (q b * q y) at ht
    rw [mul_mul_mul_comm] at ht
    exact pos_of_mul_pos_left ht (mul_self_nonneg _)
  rw [hl.1,hr.1,pow_one,pow_one,smul_eq_mul,smul_eq_mul,mul_mul_mul_comm]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr ha') (sub_pos.mpr hb')) hq''

theorem simple_persistent {ι : Type} {l : Filter ι} {f : ι → ℝ → ℝ} {U : Set ℝ}
    (ha : AnalyticAt ℝ g y) (ho : analyticOrderAt g y = 1) (hU : U ∈ 𝓝 y)
    (hlim : ∀ x ∈ U, Tendsto (fun i => f i x) l (𝓝 (g x)))
    (hf : ∀ᶠ i in l, AnalyticOnNhd ℝ (f i) U ∧ zeros (f i) U ≤ analyticOrderAt g y)
    (hV : V ∈ 𝓝 y) : ∀ᶠ i in l, ∃ z ∈ V, f i z = 0 ∧ analyticOrderAt (f i) z = 1 := by
  obtain ⟨a,b,ha',hb',hs,h⟩ := simple_interval ha ho (inter_mem hU hV)
  have he := (hlim a (hs (left_mem_Icc.mpr (ha'.trans hb').le)).1).mul
    (hlim b (hs (right_mem_Icc.mpr (ha'.trans hb').le)).1)
  filter_upwards [hf,he.eventually (gt_mem_nhds h)] with i hi he'
  obtain ⟨z,hz,hz'⟩ := bracket_zero (F := f i) (I := (a,b))
    ⟨ha'.trans hb',hi.1.continuousOn.mono (fun _ hx => (hs hx).1),he'⟩
  have hu := hs (Ioo_subset_Icc_self hz)
  exact ⟨z,hu.2,hz',le_antisymm ((order_le_zeros _ hu.1).trans (hi.2.trans_eq ho))
    (Order.one_le_iff_pos.mpr (pos_of_ne_zero ((hi.1 z hu.1).analyticOrderAt_ne_zero.mpr hz')))⟩

theorem stableInterval : StableInterval := by
  intro T f g _ h
  constructor
  · apply zeros_compact isCompact_Icc
    intro y hy
    by_cases ho : analyticOrderAt g y = ⊤
    · exact ⟨univ,univ_mem,Eventually.of_forall fun i => by rw [ho]; exact le_top⟩
    obtain ⟨R,F,G,hl,hg,hf⟩ := h y hy
    obtain ⟨ρ,hρ,h'⟩ := (eventually_mem_nhdsWithin.and (local_control hl hg hf ho).2).exists
    exact ⟨_,closedBall_mem_nhds y (show 0 < ρ from hρ),h'.2.mono fun _ hn => hn.2⟩
  intro y hy ho V hV
  obtain ⟨R,F,G,hl,hg,hf⟩ := h y hy
  obtain ⟨ha,he⟩ := local_control hl hg hf (ho ▸ ENat.one_ne_top)
  obtain ⟨ρ,hρ,h'⟩ := (eventually_mem_nhdsWithin.and he).exists
  exact simple_persistent ha ho (closedBall_mem_nhds y (show 0 < ρ from hρ)) h'.1 h'.2 hV

end
end SmalePugh.Proof
end

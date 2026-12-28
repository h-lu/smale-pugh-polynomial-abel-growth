module

public import SmalePugh.Proof.FourExterior
public import SmalePugh.Proof.AllDistributions
import Mathlib.Tactic.Linarith

/-!
# Nine is the local maximum in an open neighborhood of the given center
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Match
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open scoped ContDiff
open Polynomial


variable {r₀ : ℝ} {p : Pair}

theorem local_counts (h : ¬Center p (-1) → Alternative p r₀) :
    signed p (-1) 1 + signed p (-1) (-1) ≤ 8 ∧ count p (-1) ≤ 9 := by
  by_cases hc : Center p (-1)
  · simp [count,signed,center_no_isolated hc]
  have hu : mass p ≤ 8 := by
    rcases (h hc).2 with h|⟨h|h,_⟩
    · exact h.trans (by decide)
    · rw [h]; decide
    · rw [h]
  obtain ⟨hm,hs,_,hb,_⟩ := realCounts p hc
  exact ⟨hs.trans (le_add_self.trans (hm.symm.trans_le hu)),
    hb.trans ((add_le_add hu le_rfl).trans (by decide))⟩

theorem neighborhood :
    ∀ r₀ : ℝ, 0 < r₀ → ∃ U : Set Cubics, IsOpen U ∧ base ∈ U ∧
      (∀ u ∈ U, ¬ Center (pair u) (-1) → Alternative (pair u) r₀) ∧
      (∃ u ∈ U, FourOutside (pair u) r₀) ∧
      (∀ i j : ℕ, (∃ u ∈ U, Split (pair u) (-1) i j) ↔ i + j ≤ 8) ∧
      (∀ i j : ℕ, i + j ≤ 8 → ∀ V ∈ 𝓝 base,
        ∃ u ∈ U ∩ V, RationalCubics (pair u) ∧ Realizes (pair u) (-1) i j) ∧
      (∀ u ∈ U, count (pair u) (-1) ≤ 9) ∧
      (∃ u ∈ U, count (pair u) (-1) = 9) := by
  intro r₀ hr₀
  obtain ⟨U,hU,hopen,hbase⟩ := mem_nhds_iff.mp (full_alternative hr₀)
  have hn := hopen.mem_nhds hbase
  have ha (q : Cubics) (hq : q ∈ U) : ¬Center (pair q) (-1) → Alternative (pair q) r₀ :=
    hU hq
  refine ⟨U,hopen,hbase,ha,outer_attain hr₀ hn ha,?_,?_,
    fun q hq => (local_counts (ha q hq)).2,?_⟩
  · intro i j
    constructor
    · rintro ⟨q,hq,h₁,h₂⟩
      have h := (local_counts (ha q hq)).1
      rw [h₁,h₂] at h
      exact_mod_cast h
    intro hij
    obtain ⟨q,hq,_,he⟩ := Weight.rational_near i j hij hn
    exact ⟨q,hq,he.1⟩
  · exact fun i j hij _ hV => Weight.rational_near i j hij (inter_mem hn hV)
  obtain ⟨q,hq,_,he⟩ := Weight.rational_near 8 0 (by decide) hn
  exact ⟨q,hq,by simpa using he.2.2.1⟩

end
end SmalePugh.Proof.Match
end

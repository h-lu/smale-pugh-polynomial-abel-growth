module

public import SmalePugh.Proof.PositiveBase
import Mathlib.Tactic.Linarith

/-!
# Simultaneous whole-interval references for the two signs
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Second
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Kinetics Generic Gaps Nodes Polynomial Real

namespace Matched
variable {g : Polynomial ℝ} {n q m : ℕ} {d : Design g n q m} (a : Matched d)

theorem positive : ∀ᶠ δ in pointFilter, PositiveLoop (a.P δ) := by
  have hh : ∀ᶠ δ in pointFilter, ∀ t ∈ unitSeg, 0 < (a.P δ).eval t := by
    apply filter_uniform isCompact_Icc
    intro t ht
    by_cases he : ∀ i, t ≠ d.s.x i
    · exact (a.P_limit t).eventually (lt_mem_nhds (d.b.positive_H ht he))
    push Not at he
    obtain ⟨⟨i,j⟩,rfl⟩ := he
    cases i
    · exact a.P_down_positive j
    exact (a.up j).pos (d.Qpos _)
  exact hh.mono fun _ h => ⟨d.P_ends _ _,h⟩

theorem clear :
    ∀ᶠ δ in pointFilter, ∀ t ∈ unitSeg, (δ^(2*q+2))^2 ≤ a.U δ t := by
  apply filter_uniform isCompact_Icc
  intro t ht
  have hh : Clear t (fun δ => δ^(2*q+2)) a.U := by
    by_cases he : ∀ i, t ≠ d.s.x i
    · exact exterior_clear (small_power (by omega)) (a.U_limit t)
        (sq_pos_of_pos (d.b.positive_H ht he))
    push Not at he
    obtain ⟨⟨i,j⟩,rfl⟩ := he
    cases i
    · exact a.down_clear j
    exact a.up_clear j
  exact hh.mono fun _ h => h.le

theorem minus : ∀ᶠ δ in pointFilter, Reference (a.pair δ) (-1) (a.U δ) := by
  filter_upwards [a.EQ,a.clear,a.ends] with δ hδ hc he
  refine hδ.reference ?_ ?_ he hc
  · intro t
    simp only [pair,quadratic,RationalPair,negative,derivative_pow,eval_mul,eval_pow,
      eval_C,eval_neg,eval_add]
    norm_num
    ring
  intro t
  simp only [pair,quadratic,RationalPair,negative,eval_mul,eval_C]
  ring

def ref (i : Bool) (δ : ℝ) := if i then squares (a.P δ) else a.U δ

theorem both (i : Bool) : ∀ᶠ δ in pointFilter, Reference (a.pair δ) (sgn i) (a.ref i δ) := by
  cases i
  · exact a.minus
  exact a.positive.mono fun _ hp => square_reference _ hp

theorem ref_limit (i : Bool) :
    LocalLimit pointFilter (a.ref i) (fun t => (d.b.H 0).eval t ^ 2) := by
  cases i
  · exact a.U_limit
  exact fun t => (a.P_limit t).pow 2

theorem ref_far (i : Bool) (u : Tag) :
    Beyond (d.s.x u) (fun δ => δ^(2*q+2)) (numer g (sgn i) q) (a.ref i) := by
  rcases u with ⟨k,j⟩
  cases i <;> cases k
  · exact a.far_beyond j (-1)
  · exact a.U_up_far j
  · exact a.squares_down_far j
  exact a.squares_up_far j 1

theorem ref_local (i j : Bool) :
    LocalLimit pointFilter (fun δ => rescaled (a.ref i δ) (d.s.x (i,j)) δ (δ^(2*q+1)))
      (fun v => (d.Q (i,j)).eval v ^ 2) := by
  cases i
  · exact a.near_profile j
  exact a.squares_up j

theorem ref_inactive (i j : Bool) :
    ∃ b : ℝ, 0 < b ∧ LocalLimit pointFilter
      (fun δ => rescaled (a.ref i δ) (d.s.x (!i,j)) δ (δ^q)) (fun _ => b) := by
  cases i
  · exact ⟨_,mul_pos (by norm_num) (d.b.ideal_pos j),a.U_up_local j⟩
  exact ⟨_,sq_pos_of_pos (d.b.R_pos j),a.squares_down j⟩
end Matched

end
end SmalePugh.Proof.Second
end

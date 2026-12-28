module

public import SmalePugh.Proof.LayerPassage
import Mathlib.Tactic.Linarith

/-!
# Tracking on a band and removal of the auxiliary truncation
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Kinetics
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Real Metric Scalar

variable {ι : Type} {l : Filter ι} {A B r s z w : ℝ} {U V : ι → RHS}
  {Y : ι → ℝ → ℝ}

theorem tracked_existence (hab : A ≤ B)
    (hu : ∀ᶠ i in l, RegularOn (U i) (Icc A B ×ˢ Icc (r-1) (s+1)))
    (hv : ∀ᶠ i in l, Trace (V i) A B (Y i) ∧
      ∀ t ∈ Icc A B, Y i t ∈ Icc r s ∧ Antitone (V i t))
    (he : SmallDefect l (fun _ => A) (fun _ => B) (Icc (r-1) (s+1))
      (fun i t x => U i t x - V i t x))
    (ha : Tendsto (fun i => Y i A) l (𝓝 z)) (hb : Tendsto (fun i => Y i B) l (𝓝 w)) :
    ∃ X : ι → ℝ → ℝ, (∀ᶠ i in l, Follows (U i) A B z (X i)) ∧
      Tendsto (fun i => X i B) l (𝓝 w) := by
  let T (i : ι) := clamped (Y i) 1 (U i)
  let W (i : ι) := clamped (Y i) 1 (V i)
  have hc : ∀ᶠ i in l, ∀ t ∈ Icc A B, closedBall (Y i t) 1 ⊆ Icc (r-1) (s+1) := by
    filter_upwards [hv] with i hi t ht
    rw [Real.closedBall_eq_Icc]
    exact Icc_subset_Icc (by gcongr; exact (hi.2 _ ht).1.1) (by gcongr; exact (hi.2 _ ht).1.2)
  have hx : ∀ᶠ i in l, ∃ x, Follows (T i) A B z x := by
    filter_upwards [hu,hv,hc] with i hi h' h
    obtain ⟨K,hK⟩ := hi.clamp (isCompact_Icc.prod isCompact_Icc)
      (on_segment hab h'.1).1 zero_le_one (fun t ht u hu => ⟨ht,h _ ht hu⟩)
    exact hK.solution hab z
  have hx' (i : ι) : ∃ x, (∃ y, Follows (T i) A B z y) → Follows (T i) A B z x := by
    by_cases h : ∃ y, Follows (T i) A B z y
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    exact ⟨fun _ => 0,fun hy => (h hy).elim⟩
  choose X hX using hx'
  have hX' : ∀ᶠ i in l, Follows (T i) A B z (X i) := hx.mono hX
  have h₀ : Tendsto (fun i => X i A) l (𝓝 z) :=
    tendsto_const_nhds.congr' (hX'.mono fun i hi => hi.1.symm)
  have hd : SmallDefect l (fun _ => A) (fun _ => B) univ (fun i t x => T i t x - W i t x) := by
    intro ε hε
    filter_upwards [he _ hε,hc] with i hi hi'
    obtain ⟨f,g,hf,hg⟩ := hi
    exact ⟨f,g,hf,fun t ht x _ => hg t ht _ (hi' t ht (clip_mem zero_le_one _ t x))⟩
  have ht : ∀ ε > 0, ∀ᶠ i in l, ∀ t ∈ Icc A B, |X i t - Y i t| ≤ ε := by
    apply track (U := T) (V := W) hd _ h₀ ha
    filter_upwards [hX',hv] with i hi hi'
    have hy : Trace (W i) A B (Y i) := by
      refine ⟨rfl,hi'.1.2.1,fun t ht => ?_⟩
      rw [show W i t (Y i t) = V i t (Y i t) from clamp_eq (by simp)]
      exact hi'.1.2.2 _ ht
    refine ⟨⟨rfl,hi.2⟩,hy,fun t ht => Or.inr ⟨mem_univ _,?_⟩⟩
    exact (hi'.2 t ht).2.comp_monotone (fun u v huv => min_le_min (max_le_max huv le_rfl) le_rfl)
  refine ⟨X,?_,tracking_limit (a := fun _ => A) (b := fun _ => B)
    (Eventually.of_forall (fun _ => hab)) ht hb⟩
  filter_upwards [hX',ht 1 one_pos] with i hi h
  refine ⟨hi.1,hi.2.1,fun t ht => ?_⟩
  have hd := hi.2.2 t ht
  have hdist : dist (X i t) (Y i t) ≤ 1 := by
    rw [Real.dist_eq]
    exact h _ ((uIcc_of_le hab) ▸ ht)
  rwa [show T i t (X i t) = U i t (X i t) from clamp_eq hdist] at hd

end
end SmalePugh.Proof.Kinetics
end

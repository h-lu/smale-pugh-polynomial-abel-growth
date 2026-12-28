module

public import SmalePugh.Proof.Brackets

/-!
# A single shift for a finite selection

There are two sides for every selected initial value. At least half of
these admit the same sign of shift, and finitely many eventual bounds
can all be met with the same magnitude.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof
open Support Support.Planar
public section
namespace Scalar

theorem majority {N : ℕ} (f : Fin N × Bool → Bool) :
    ∃ b, ∃ i : Fin N ↪ Fin N × Bool, ∀ j, f (i j) = b := by
  classical
  let P := fun x => f x = true
  by_cases h : N ≤ Fintype.card {x // P x}
  · obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin N) ≤ Fintype.card {x // P x} by simpa)
    exact ⟨true,i.trans (Function.Embedding.subtype P),fun j => (i j).2⟩
  · have h' : Fintype.card (Fin N) ≤ Fintype.card {x // ¬ P x} := by
      rw [Fintype.card_subtype_compl,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
      omega
    obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le h'
    refine ⟨false,i.trans (Function.Embedding.subtype _),fun j => ?_⟩
    exact Bool.eq_false_iff.mpr (i j).2

theorem simultaneous {F : RHS} {N : ℕ} {r : Fin N → ℝ} (hi : Function.Injective r)
    {U : Fin N → Set (ℝ × ℝ)} (ho : ∀ i, IsOpen (U i))
    (ha : ∀ i, AnalyticOnNhd ℝ (Function.uncurry F) (U i))
    (hr : ∀ i, IsolatedAt F (U i) (r i))
    {V : Set ℝ} (hV : ∀ i, V ∈ 𝓝 (r i)) :
    ∃ plus, ∀ᶠ δ in 𝓝[>] (0:ℝ), ∃ I : Fin N → ℝ × ℝ, Separated I ∧
      ∀ i, Icc (I i).1 (I i).2 ⊆ V ∧
        ∃ j R, ScalarBracket (shift F (oriented plus δ)) (U j) (I i) R := by
  obtain ⟨W,hw,hd⟩ := (finite_range r).t2_separation
  let S := fun z : Fin N × Bool => (V ∩ W (r z.1)) ∩ side z.2 (r z.1)
  have hs {u v : Fin N × Bool} (hne : u ≠ v) : Disjoint (S u) (S v) := by
    rcases u with ⟨i,b⟩
    rcases v with ⟨j,c⟩
    by_cases he : i = j
    · subst j
      cases b <;> cases c
      · exact (hne rfl).elim
      · exact disjoint_left.mpr (fun x hx hy => lt_asymm (show x < r i from hx.2) hy.2)
      · exact disjoint_left.mpr (fun x hx hy => lt_asymm (show r i < x from hx.2) hy.2)
      · exact (hne rfl).elim
    · exact disjoint_left.mpr fun _ hu hv => disjoint_left.mp
        (hd (mem_range_self _) (mem_range_self _) (hi.ne he)) hu.1.2 hv.1.2
  have each (z : Fin N × Bool) :
      ∃ plus, ∀ᶠ δ in 𝓝[>] (0:ℝ), ∃ I, Icc I.1 I.2 ⊆ S z ∧
        ∃ R, ScalarBracket (shift F (oriented plus δ)) (U z.1) I R :=
    one_side (ho _) (ha _) (hr _) (inter_mem (hV _) ((hw _).2.mem_nhds (hw _).1)) z.2
  choose f hf using each
  obtain ⟨b,i,hi'⟩ := majority f
  refine ⟨b,?_⟩
  filter_upwards [eventually_all.mpr hf] with δ h
  choose J hJ hbr using h
  refine ⟨fun j => J (i j),⟨fun j => ?_,fun j k hjk =>
    (hs (i.injective.ne hjk)).mono (hJ _) (hJ _)⟩,fun j => ?_⟩
  · obtain ⟨_,hR⟩ := hbr (i j)
    exact hR.1.1
  · have h := hbr (i j)
    rw [hi'] at h
    exact ⟨fun _ hx => (hJ _ hx).1.1,_,h⟩

theorem oriented_abs (plus : Bool) {δ : ℝ} (h : 0 < δ) : |oriented plus δ| = δ := by
  cases plus <;> simp [oriented,h.le]

end Scalar

theorem simultaneousCrossings : SimultaneousCrossings := by
  intro F U ho hF N r hi hr V hV hv ε hε
  obtain ⟨plus,h⟩ := Scalar.simultaneous (U := fun _ => U) hi (fun _ => ho) (fun _ => hF)
    hr (V := V) (fun i => hV.mem_nhds (hv (mem_range_self i)))
  obtain ⟨δ,hδ,I,hI,hbr⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hε)).and h).exists
  refine ⟨Scalar.oriented plus δ,?_,?_,I,hI,fun i => ?_⟩
  · rw [Scalar.oriented_abs _ hδ.1]; exact hδ.1
  · rw [Scalar.oriented_abs _ hδ.1]; exact hδ.2
  · obtain ⟨hi,_,hR⟩ := hbr i
    exact ⟨hi,hR⟩

end
end SmalePugh.Proof
end

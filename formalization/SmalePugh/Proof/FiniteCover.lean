module

public import SmalePugh.Proof.RootMass
import Mathlib.Tactic.Linarith

/-!
# Bounds on a compact set by the full local orders of a limit
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section


variable {K : Type} [RCLike K] {f g : K → K} {S T : Set K}

theorem zeros_union_le (f : K → K) (S T : Set K) :
    zeros f (S ∪ T) ≤ zeros f S + zeros f T := by
  rw [zeros_split f (show S ⊆ S ∪ T from subset_union_left)]
  exact add_le_add le_rfl (zeros_mono _ (fun _ h => h.1.resolve_left h.2))

theorem zeros_cover {ι : Type} (f : K → K) (U : ι → Set K) (t : Finset ι) :
    zeros f (⋃ i ∈ t, U i) ≤ ∑ i ∈ t, zeros f (U i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [zeros]
  | @insert i t hi ih =>
    simp only [Finset.mem_insert,iUnion_iUnion_eq_or_left,Finset.sum_insert hi]
    exact (zeros_union_le ..).trans (add_le_add le_rfl ih)

theorem zeros_compact {ι : Type} {l : Filter ι} {F : ι → K → K}
    (hc : IsCompact S) (h : ∀ x ∈ S, ∃ U ∈ 𝓝 x,
      ∀ᶠ i in l, zeros (F i) U ≤ analyticOrderAt g x) :
    ∀ᶠ i in l, zeros (F i) S ≤ zeros g S := by
  choose U hU hB using h
  obtain ⟨t,ht⟩ := hc.elim_nhds_subcover' U hU
  filter_upwards [(eventually_all_finset t).mpr (fun x _ => hB x x.2)] with i hi
  exact (zeros_mono (F i) ht).trans ((zeros_cover _ _ _).trans
    ((Finset.sum_le_sum hi).trans (sum_le_tsum (f := fun z : S => analyticOrderAt g z) t)))

end
end SmalePugh.Proof
end

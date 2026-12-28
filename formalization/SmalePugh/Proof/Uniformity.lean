module

public import SmalePugh.Proof.OvalBrackets
public import SmalePugh.Proof.Counts

/-!
# Conditional uniformity and attainment

The auxiliary comparison here is unconditional. A finite selection of
isolated initial values injects into the union of two sets of periodic
images of degree at most 3d+17. No compactness or a priori finiteness of
the set of all isolated values is needed.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof
open Support Support.Flow Support.Planar
public section

theorem cycles_le_Hpl {f g : BiPoly} {d : ℕ} (hd : DegreeField f g d) :
    {C | LimitCycle f g C}.encard ≤ Hpl d :=
  le_iSup_of_le f (le_iSup_of_le g (le_iSup_of_le hd.1 (le_iSup_of_le hd.2 le_rfl)))

namespace Oval

theorem two_fields {d n : ℕ} {p : Pair} (hd : DegreeLE p d) (r : Fin n → ℝ)
    (hi : Function.Injective r) (hr : ∀ i, r i ∈ isolated p 0) :
    (n : ℕ∞) ≤ Hpl (d*3+17) + Hpl (d*3+17) := by
  obtain ⟨U,hU,hdj⟩ := (finite_range r).t2_separation
  have hsim : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ i,
      Witness p (U (r i)) δ η ∨ Witness p (U (r i)) (-δ) η := by
    simp only [eventually_all]
    exact fun i => witness (hr i) ((hU _).2.mem_nhds (hU _).1)
  obtain ⟨δ,hδ⟩ := hsim.exists
  obtain ⟨η,hη⟩ := hδ.exists
  obtain ⟨f,g,hfg,he⟩ := polynomial hd δ η (η^2)
  obtain ⟨f',g',hfg',he'⟩ := polynomial hd (-δ) η (η^2)
  let S := {C | LimitCycle f g C}
  let S' := {C | LimitCycle f' g' C}
  have hcycle (i : Fin n) :
      ∃ C ∈ S ∪ S', ∃ u, C ∩ sectionSet = {u} ∧ height (η^2) u ∈ U (r i) := by
    rcases hη i with h | h
    · obtain ⟨C,hc,hu⟩ := h f g he
      exact ⟨C,Or.inl hc,hu⟩
    · obtain ⟨C,hc,hu⟩ := h f' g' he'
      exact ⟨C,Or.inr hc,hu⟩
  choose C hC hsect using hcycle
  refine le_trans ?_ ((encard_union_le S S').trans
    (add_le_add (cycles_le_Hpl hfg) (cycles_le_Hpl hfg')))
  refine (le_encard_iff_exists_fin_injective _ _).mpr ⟨C,hC,?_⟩
  intro i j heq
  by_contra hne
  have hdis := hdj (mem_range_self i) (mem_range_self j) (hi.ne hne)
  obtain ⟨u,hu,hui⟩ := hsect i
  obtain ⟨v,hv,hvj⟩ := hsect j
  exact different_sections hdis hu hui hv hvj heq

theorem comparison (d : ℕ) : HP d ≤ Hpl (d*3+17) + Hpl (d*3+17) := by
  apply iSup₂_le
  intro p hd
  apply ENat.forall_natCast_le_iff_le.mp
  intro n hn
  obtain ⟨r,hr,hi⟩ := (le_encard_iff_exists_fin_injective (isolated p 0) n).mp hn
  exact two_fields hd r hi hr

end Oval
end
end SmalePugh.Proof
end

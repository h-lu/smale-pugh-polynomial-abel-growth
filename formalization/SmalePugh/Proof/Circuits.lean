module

public import SmalePugh.Proof.Section
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Analytic section maps and lower bounds for the number of limit cycles
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof
open Support Support.Planar Support.Flow
public section

theorem bracket_zero {F : ℝ → ℝ} {I : ℝ × ℝ} (h : Bracket F I) :
    ∃ r ∈ Ioo I.1 I.2, F r = 0 := by
  obtain ⟨hI,hF,h⟩ := h
  rcases mul_neg_iff.mp h with h | h
  · exact intermediate_value_Ioo' hI.le hF (show (0:ℝ) ∈ Ioo (F I.2) (F I.1) from h.symm)
  · exact intermediate_value_Ioo hI.le hF (show (0:ℝ) ∈ Ioo (F I.1) (F I.2) from h)

theorem isolated_return {T : ℝ → ℝ} {I : ℝ × ℝ} (ht : AnalyticOnNhd ℝ T (Icc I.1 I.2))
    (hb : Bracket (fun s => T s - s) I) :
    ∃ r ∈ Ioo I.1 I.2, T r = r ∧ ∀ᶠ s in 𝓝 r, T s = s → s = r := by
  obtain ⟨r,hr,he⟩ := bracket_zero hb
  refine ⟨r,hr,sub_eq_zero.mp he,?_⟩
  have hm := Ioo_subset_Icc_self hr
  rcases (ht _ hm).eventually_eq_or_eventually_ne analyticAt_id with h | h
  · have e : T I.1 = I.1 := ht.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_id
      isPreconnected_Icc hm h (left_mem_Icc.mpr hb.1.le)
    have hneg := hb.2.2
    simp [e] at hneg
  · filter_upwards [eventually_nhdsWithin_iff.mp h] with s hs
    exact fun hs' => Classical.byContradiction (fun he' => hs he' hs')

theorem cycle_of_bracket {f g : BiPoly} {sect : Set Plane} {H : Plane → ℝ} {σ : ℝ}
    {I : ℝ × ℝ} {T : ℝ → ℝ} (hs : SectionMap f g sect H σ (Icc I.1 I.2) T)
    (hb : Bracket (fun s => T s - s) I) :
    ∃ C, LimitCycle f g C ∧ ∃ u, C ∩ sect = {u} ∧ H u ∈ Ioo I.1 I.2 := by
  obtain ⟨hv,hσ,ht,hf⟩ := hs
  obtain ⟨r,hr,he,hi⟩ := isolated_return ht hb
  have hm := strictMonoOn_of_deriv_pos (convex_Icc _ _) ht.continuousOn
    (fun x hx => (hf x (interior_subset hx)).1)
  obtain ⟨C,hc,u,hu,h⟩ := isolate_return hv hσ (Icc_mem_nhds hr.1 hr.2)
    ht.continuousOn hm (fun x hx => (hf x hx).2) he hi
  exact ⟨C,hc,u,hu,h.symm ▸ hr⟩

theorem different_sections {C D sect : Set Plane} {u v : Plane} {H : Plane → ℝ}
    {I J : Set ℝ} (hd : Disjoint I J)
    (hu : C ∩ sect = {u}) (hi : H u ∈ I) (hv : D ∩ sect = {v}) (hj : H v ∈ J) :
    C ≠ D := by
  rintro rfl
  have he : u = v := singleton_injective (hu.symm.trans hv)
  exact disjoint_left.mp hd hi (he.symm ▸ hj)

theorem isolateCircuits : IsolateCircuits := by
  intro N f g sect H I h
  have exists_cycle (i : Fin N) :
      ∃ C, LimitCycle f g C ∧ ∃ u, C ∩ sect = {u} ∧ H u ∈ Ioo (I i).1 (I i).2 := by
    obtain ⟨_,_,hs,hb⟩ := h.2 i
    exact cycle_of_bracket hs hb
  choose C hc using exists_cycle
  refine ⟨C,fun i j he => ?_,hc⟩
  by_contra hn
  obtain ⟨u,hu,hi⟩ := (hc i).2
  obtain ⟨v,hv,hj⟩ := (hc j).2
  exact different_sections (h.1.2 i j hn) hu (Ioo_subset_Icc_self hi)
    hv (Ioo_subset_Icc_self hj) he

theorem field_of_crossings {N d : ℕ} {f g : BiPoly} {sect : Set Plane} {H : Plane → ℝ}
    {I : Fin N → ℝ × ℝ} (hd : DegreeField f g d) (h : Crossings f g sect H I) :
    FieldWith d N := by
  obtain ⟨C,hi,hc⟩ := isolateCircuits N f g sect H I h
  exact ⟨f,g,hd,(le_encard_iff_exists_fin_injective _ _).mpr ⟨C,fun i => (hc i).1,hi⟩⟩

end
end SmalePugh.Proof
end

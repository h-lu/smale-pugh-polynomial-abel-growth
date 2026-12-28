module

public import SmalePugh.Proof.PackWords
import Mathlib.Tactic.Linarith

/-!
# Velocity errors concentrated near finitely many fixed times
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Kinetics
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Real Scalar

variable {ι : Type} {l : Filter ι} {K L S : Set ℝ} {F G : ι → RHS}

/-- Uniformly small integrated error on a possibly disconnected time set.
The increasing majorant is defined on the entire real line. -/
def Thin (l : Filter ι) (K S : Set ℝ) (F : ι → RHS) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∃ B B' : ℝ → ℝ,
    (∀ t, HasDerivAt B (B' t) t ∧ 0 < B' t ∧ 0 ≤ B t ∧ B t ≤ ε) ∧
    ∀ t ∈ K, ∀ x ∈ S, |F i t x| < B' t

theorem Thin.union (h : Thin l K S F) (h' : Thin l L S F) : Thin l (K ∪ L) S F := by
  intro ε hε
  filter_upwards [h _ (half_pos hε),h' _ (half_pos hε)] with i hi hi'
  obtain ⟨A,A',ha,ha'⟩ := hi
  obtain ⟨B,B',hb,hb'⟩ := hi'
  refine ⟨A+B,A'+B',fun t => ⟨(ha t).1.add (hb t).1,add_pos (ha t).2.1 (hb t).2.1,
    add_nonneg (ha t).2.2.1 (hb t).2.2.1,(add_le_add (ha t).2.2.2
      (hb t).2.2.2).trans (by linarith)⟩,fun t ht x hx => ?_⟩
  rcases ht with ht|ht
  · exact (ha' t ht x hx).trans (lt_add_of_pos_right _ (hb t).2.1)
  exact (hb' t ht x hx).trans (lt_add_of_pos_left _ (ha t).2.1)

theorem Thin.subset (h : Thin l K S F) (hL : L ⊆ K) : Thin l L S F :=
  fun ε hε => (h ε hε).mono fun _ ⟨B,B',hb,he⟩ =>
    ⟨B,B',hb,fun t ht => he t (hL ht)⟩

theorem Thin.sub (h : Thin l K S F) (h' : Thin l K S G) :
    Thin l K S (fun i t x => F i t x - G i t x) := by
  intro ε hε
  filter_upwards [h _ (half_pos hε),h' _ (half_pos hε)] with i hi hi'
  obtain ⟨A,A',ha,ha'⟩ := hi
  obtain ⟨B,B',hb,hb'⟩ := hi'
  refine ⟨A+B,A'+B',fun t => ⟨(ha t).1.add (hb t).1,add_pos (ha t).2.1 (hb t).2.1,
    add_nonneg (ha t).2.2.1 (hb t).2.2.1,(add_le_add (ha t).2.2.2
      (hb t).2.2.2).trans (by linarith)⟩,fun t ht x hx => ?_⟩
  exact (abs_sub _ _).trans_lt (add_lt_add (ha' t ht x hx) (hb' t ht x hx))

def Fades (l : Filter ι) (S : Set ℝ) (F : ι → RHS) (t : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ z in l ×ˢ 𝓝 t, ∀ x ∈ S, |F z.1 z.2 x| < ε

theorem fades_thin (hk : IsCompact K) (h : ∀ t ∈ K, Fades l S F t) : Thin l K S F := by
  intro ε hε
  let C := ε/(2*π)
  have hc : 0 < C := by unfold C; positivity
  obtain ⟨B,hB⟩ := majorant hc one_pos
  have hu : ∀ᶠ i in l, ∀ t ∈ K, ∀ x ∈ S, |F i t x| < 2*C/(1^2+t^2) := by
    apply filter_uniform hk
    intro t ht
    have hd : Continuous (fun u : ℝ => 2*C/(1^2+u^2)) :=
      continuous_const.div (by fun_prop) (fun u => by positivity)
    have hl := half_lt_self (show 0 < 2*C/(1^2+t^2) by positivity)
    filter_upwards [h t ht _ (half_pos (by positivity : 0 < 2*C/(1^2+t^2))),
      (hd.continuousAt.tendsto.comp tendsto_snd).eventually (lt_mem_nhds hl)] with z hz he x hx
    exact (hz x hx).trans he
  filter_upwards [hu] with i hi
  exact ⟨B,_,fun t => ⟨(hB t).1,by positivity,(hB t).2.1,
    (hB t).2.2.trans_eq (by unfold C; field_simp)⟩,hi⟩

theorem thin_pair {a b : ℝ} (hk : IsCompact K)
    (ha : ∃ U ∈ 𝓝 a, Thin l U S F) (hb : ∃ U ∈ 𝓝 b, Thin l U S F)
    (h : ∀ t ∈ K, t ≠ a → t ≠ b → Fades l S F t) : Thin l K S F := by
  obtain ⟨U,hu,h₁⟩ := ha
  obtain ⟨V,hv,h₂⟩ := hb
  let T := interior U ∪ interior V
  have ht : Thin l (K \ T) S F := by
    apply fades_thin (hk.diff (isOpen_interior.union isOpen_interior))
    rintro t ⟨ht,hn⟩
    exact h t ht (by rintro rfl; exact hn (.inl (mem_interior_iff_mem_nhds.mpr hu)))
      (by rintro rfl; exact hn (.inr (mem_interior_iff_mem_nhds.mpr hv)))
  apply ((h₁.union h₂).union ht).subset
  intro t ht
  exact (em (t ∈ T)).elim (fun h' => .inl (union_subset_union interior_subset interior_subset h'))
    fun hn => .inr ⟨ht,hn⟩

end
end SmalePugh.Proof.Kinetics
end

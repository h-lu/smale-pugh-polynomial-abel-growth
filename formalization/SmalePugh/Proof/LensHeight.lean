module

public import SmalePugh.Proof.PositiveHeight
import Mathlib.Tactic.Linarith

/-!
# Common choices of the lens height and reference tubes
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Lens
open Support Support.Planar Support.Lens
@[expose] public section

def translate (M : ℝ) (I : ℝ × ℝ) := (I.1+M,I.2+M)

theorem shifted_inside {I : ℝ × ℝ} {M r : ℝ} :
    r ∈ Icc (translate M I).1 (translate M I).2 ↔ r-M ∈ Icc I.1 I.2 :=
  ⟨fun h => ⟨le_sub_iff_add_le.mpr h.1,sub_le_iff_le_add.mpr h.2⟩,
    fun h => ⟨le_sub_iff_add_le.mp h.1,sub_le_iff_le_add.mp h.2⟩⟩

theorem shifted_separated {N : ℕ} {I : Fin N → ℝ × ℝ} (h : Separated I) (M : ℝ) :
    Separated (fun i => translate M (I i)) :=
  ⟨fun i => add_lt_add_left (h.1 i) _,
    fun i j hne => disjoint_left.mpr fun _ hi hj =>
      disjoint_left.mp (h.2 i j hne) (shifted_inside.mp hi) (shifted_inside.mp hj)⟩

theorem shifted_reference {p : Pair} {l u M : ℝ} {I : ℝ × ℝ} {T : ℝ → ℝ}
    (hM : -l < M) (hlu : l < u) (hs : 0 < l ∨ u < 0)
    (hT : ScalarBracket (reciprocal p) (univ ×ˢ Ioo l u) I T) :
    Reference p false 1 M (translate M I) (fun r => T (r-M) + M) := by
  have he : (fun t => T (t-M) + M - t) = (fun r => T r-r) ∘ (fun t => t-M) := by
    funext t
    simp only [Function.comp_apply]
    ring
  refine ⟨l+M,u+M,by linarith,by linarith,?_,⟨add_lt_add_left hT.1.1 _,?_,?_⟩,?_⟩
  · rintro ⟨ha,hb⟩
    rcases hs with h | h <;> linarith
  · rw [he]
    exact hT.1.2.1.comp (continuous_id.sub continuous_const).continuousOn
      (fun _ h => shifted_inside.mp h)
  · simpa only [translate,add_sub_cancel_right,add_sub_add_right_eq_sub] using hT.1.2.2
  · intro r hr
    obtain ⟨x,hx,h₁,hu⟩ := hT.2 _ (shifted_inside.mp hr)
    refine ⟨fun t => x t + M,⟨by simp [hx.1],hx.2.1.add continuousOn_const,?_⟩,
      congrArg (· + M) h₁,fun t ht => ⟨mem_univ _,add_lt_add_left (hu t ht).2.1 _,
        add_lt_add_left (hu t ht).2.2 _⟩⟩
    intro t ht
    simpa only [target,Bool.false_eq_true,ite_false,add_sub_cancel_right] using
      (hx.2.2 t ht).add_const M

theorem chooseHeight : ChooseHeight := by
  intro p pos N s hs ε hε
  obtain ⟨δ,hδ,hε',hm,_,I,hI,hb⟩ :=
    prepare p pos N s hs univ isOpen_univ (fun _ => mem_univ _) ε hε
  let q : Pair := (p.1,p.2 + Polynomial.C δ)
  cases pos
  · choose l u h using fun i => (hb i).2
    obtain ⟨a,ha⟩ := Finite.bddAbove_range (fun i => -l i)
    obtain ⟨M,hM⟩ := exists_gt (max a 0)
    refine ⟨δ,1,M,hδ,hε',⟨rfl,(le_max_right _ _).trans_lt hM⟩,hm,neg_ne_zero.mpr hm,
      _,shifted_separated hI M,fun i => ?_⟩
    obtain ⟨hlu,hs,_,T,hT⟩ := h i
    exact ⟨_,shifted_reference ((ha (mem_range_self i)).trans_lt
      ((le_max_left _ _).trans_lt hM)) hlu hs hT⟩
  · have h (i : Fin N) : ∃ l u, 0 < l ∧ l < u ∧
        ∃ T, ScalarBracket (reciprocal q) (univ ×ˢ Ioo l u) (I i) T := by
      obtain ⟨_,l,u,hlu,_,hl,hT⟩ := hb i
      exact ⟨l,u,hl rfl,hlu,hT⟩
    obtain ⟨α,hα,he,hf⟩ := positive_height hm I h
    exact ⟨δ,α,0,hδ,hε',hα,hm,he,I,hI,hf⟩

end
end SmalePugh.Proof.Lens
end

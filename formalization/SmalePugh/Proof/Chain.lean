module

public import SmalePugh.Proof.TurnLimits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Joining flights along a common autonomous vector field
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Compress
open Support Support.Flow Support.Lens Support.Compression Support.Planar
@[expose] public section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : ℝ → E → E} {a b c : ℝ} {x y : ℝ → E} {p q : E}

theorem join_paths (hab : a ≤ b) (hbc : b ≤ c)
    (hx : Follows F a b p x) (hy : Follows F b c q y) (he : x b = q) :
    ∃ z, Follows F a c p z ∧ EqOn z x (Icc a b) ∧ EqOn z y (Icc b c) := by
  let z := fun s => if s ≤ b then x s else y s
  have hl : EqOn z x (Icc a b) := fun _ h => ite_eq_left h.2
  have hr : EqOn z y (Icc b c) := by
    intro s h
    rcases h.1.eq_or_lt with rfl|h
    · simp [z,he,hy.1]
    exact ite_eq_right h.not_ge
  unfold Follows at *
  rw [uIcc_of_le hab] at hx
  rw [uIcc_of_le hbc] at hy
  have dl (s) (h : s ∈ Icc a b) : HasDerivWithinAt z (F s (z s)) (Icc a b) s := by
    rw [hl h]
    exact (hx.2.2 s h).congr hl (hl h)
  have dr (s) (h : s ∈ Icc b c) : HasDerivWithinAt z (F s (z s)) (Icc b c) s := by
    rw [hr h]
    exact (hy.2.2 s h).congr hr (hr h)
  have hd (s) (h : s ∈ Icc a c) : HasDerivWithinAt z (F s (z s)) (Icc a c) s := by
    rcases lt_trichotomy s b with hs|rfl|hs
    · apply (dl s ⟨h.1,hs.le⟩).mono_of_mem_nhdsWithin
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hs)]
        with t ht hu using ⟨ht.1,le_of_lt hu⟩
    · rw [← Icc_union_Icc_eq_Icc hab hbc]
      exact (dl s (right_mem_Icc.mpr hab)).union (dr s (left_mem_Icc.mpr hbc))
    · apply (dr s ⟨hs.le,h.2⟩).mono_of_mem_nhdsWithin
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hs)]
        with t ht hu using ⟨le_of_lt hu,ht.2⟩
  refine ⟨z,?_,hl,hr⟩
  rw [uIcc_of_le (hab.trans hbc)]
  exact ⟨(hl (left_mem_Icc.mpr hab)).trans hx.1,fun s h => (hd s h).continuousWithinAt,hd⟩

def Piece (f g : BiPoly) (σ : ℝ) (S : Set Plane) (p q : Plane) :=
  ∃ T, 0 < T ∧ ∃ z, Follows (fun _ x => σ • field f g x) 0 T p z ∧ z T = q ∧
    ∀ s ∈ Ioo 0 T, z s ∉ S

variable {f g : BiPoly} {σ : ℝ} {S : Set Plane} {u v w : Plane}

theorem Piece.append (h : Piece f g σ S u v) (h' : Piece f g σ S v w) (hv : v ∉ S) :
    Piece f g σ S u w := by
  obtain ⟨T,hT,x,hx,he,hi⟩ := h
  obtain ⟨R,hR,y,hy,hf,hj⟩ := h'
  let A := fun _ : ℝ => fun a => σ • field f g a
  let r := fun t => t-T
  have hm : MapsTo r (Icc T (T+R)) (Icc 0 R) :=
    fun _ ht => ⟨sub_nonneg.mpr ht.1,sub_le_iff_le_add'.mpr ht.2⟩
  have htr := le_add_of_nonneg_right (a := T) hR.le
  have hh : Follows A T (T+R) v (y ∘ r) := by
    unfold Follows at *
    rw [uIcc_of_le hR.le] at hy
    rw [uIcc_of_le htr]
    refine ⟨by simp [r,hy.1],hy.2.1.comp (continuous_id.sub continuous_const).continuousOn hm,?_⟩
    intro s hs
    simpa only [one_smul] using!
      (hy.2.2 _ (hm hs)).scomp s ((hasDerivAt_id' s).sub_const T).hasDerivWithinAt hm
  obtain ⟨z,hz,h₁,h₂⟩ := join_paths hT.le htr hx hh he
  refine ⟨T+R,add_pos hT hR,z,hz,?_,fun s hs => ?_⟩
  · rw [h₂ (right_mem_Icc.mpr htr)]
    simp [r,hf]
  · rcases lt_trichotomy s T with h|rfl|h
    · rw [h₁ ⟨hs.1.le,h.le⟩]
      exact hi _ ⟨hs.1,h⟩
    · rw [h₁ (right_mem_Icc.mpr hT.le),he]
      exact hv
    · rw [h₂ ⟨h.le,hs.2.le⟩]
      exact hj _ ⟨sub_pos.mpr h,sub_lt_iff_lt_add'.mpr hs.2⟩

end
end SmalePugh.Proof.Compress
end

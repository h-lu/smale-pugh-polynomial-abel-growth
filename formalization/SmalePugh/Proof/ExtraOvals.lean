module

public import SmalePugh.Proof.Alternating

/-!
# The high and bounded crossings coexist in one polynomial field
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Lens
open Support Support.Lens Support.Planar
@[expose] public section

variable {n N : ℕ} {I : Fin N → ℝ × ℝ}

theorem trim_separated {z : Fin (n+1) → ℝ} {J : Fin n → ℝ × ℝ}
    (hz : StrictMono z) (h : ∀ i, (J i).1 < (J i).2)
    (hs : ∀ i, Icc (J i).1 (J i).2 ⊆ Ioo (z i.castSucc) (z i.succ)) :
    Separated J := by
  refine ⟨h,fun i j hij => disjoint_left.mpr ?_⟩
  intro x hi hj
  rcases lt_or_gt_of_ne hij with h | h
  · exact (hs _ hj).1.not_ge ((hs _ hi).2.le.trans (hz.monotone (Fin.succ_le_castSucc_iff.mpr h)))
  exact (hs _ hi).1.not_ge ((hs _ hj).2.le.trans (hz.monotone (Fin.succ_le_castSucc_iff.mpr h)))

namespace Frame

variable (A : Frame)

theorem high_crossings {z : Fin (n+1) → ℝ} (hz : StrictMono z)
    (hu : ∀ i, z i ∈ Ioo 0 (peak A.α))
    (hs : ∀ i : Fin n, oval A.c A.α (z i.castSucc)*oval A.c A.α (z i.succ) < 0)
    (L : ℝ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ f g, field f g = lens A.c A.pos A.α A.M e →
      ∃ J : Fin n → ℝ × ℝ, Crossings f g (lower A.α) (height A.α e) J ∧
        ∀ i, L < (J i).1 := by
  have hbig : ∀ᶠ e in 𝓝[>] (0:ℝ), L*e < z 0 := by
    have h := (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)) (a := 0))).const_mul L
    exact h.eventually (gt_mem_nhds (by simpa using (hu 0).1))
  have he := eventually_all.mpr (fun i => high_bracket A
    (hu i.castSucc).1 (hz Fin.castSucc_lt_succ) (hu i.succ).2 (hs i))
  filter_upwards [he,hbig,self_mem_nhdsWithin] with e h hL he f g hf
  choose J R hJ hR hbr using (fun i => h i f g hf)
  have he' : 0 < e := he
  have hz' : StrictMono (fun i => z i/e) :=
    fun _ _ h => div_lt_div_of_pos_right (hz h) he'
  refine ⟨J,⟨trim_separated hz' (fun i => (hbr i).1) hJ,
    fun i => ⟨1,R i,hR i,hbr i⟩⟩,fun i => ?_⟩
  have h0 : L < z i.castSucc/e :=
    (lt_div_iff₀ he').mpr (hL.trans_le (hz.monotone (Fin.zero_le _)))
  exact h0.trans (hJ i (left_mem_Icc.mpr (hbr i).1.le)).1

theorem bounded_crossings (hI : Separated I)
    (hr : ∀ i, ∃ T, Reference A.p A.pos A.α A.M (I i) T) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ f g, field f g = lens A.c A.pos A.α A.M e →
      Crossings f g (lower A.α) (height A.α e) I := by
  choose T hT using hr
  have he := eventually_all.mpr (fun i => A.bounded (hT i) one_pos)
  filter_upwards [he] with e h f g hf
  refine ⟨hI,fun i => ?_⟩
  obtain ⟨σ,R,hR,_,_,hb⟩ := h i f g hf
  exact ⟨σ,R,hR,hb⟩

end Frame

theorem extraOvals : ExtraOvals := by
  intro p pos r N α M I hr hd hm hn hi hI
  obtain ⟨c,hc,z,hz,hu,hs⟩ := choose_variations hr hd hm hn
  let A := Frame.mk p pos α M r c hm hc
  refine ⟨c,hc,fun L => ?_⟩
  obtain ⟨D,_,hL,hD⟩ := bounded_intervals I L
  filter_upwards [A.bounded_crossings hi hI,A.high_crossings hz hu hs D,self_mem_nhdsWithin]
    with e h₁ h₂ he
  obtain ⟨f,g,hfg,hf⟩ := (polynomialLift p pos r hr hd).2 c hc α M hm e he
  obtain ⟨J,hJ,hJ'⟩ := h₂ f g hf
  exact ⟨f,g,hfg,hf,h₁ f g hf,J,hJ,fun i => hL.trans_lt (hJ' i),
    fun i j => (hD i).2.trans_lt (hJ' j)⟩

end
end SmalePugh.Proof.Lens
end

module

public import SmalePugh.Proof.LensReference
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Transfer of a complete bounded bracket to one first return
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Lens
open Support Support.Lens Support.Flow Support.Planar
@[expose] public section

namespace Frame
variable (A : Frame) {σ e b r l u ε : ℝ} {f g : BiPoly}
  {y : ℝ → ℝ} {I : ℝ × ℝ} {T : ℝ → ℝ}

theorem height_position (he : 0 < e) {s : ℝ} (hs : A.valid b e s (y s)) :
    height A.α e (A.position b e y s) = b/e+y s := by
  change level A.α (point A.α s (b+e*y s))/e = _
  rw [(radius_spec A.positive s (Ioo_subset_Icc_self hs.1)).2,add_div,mul_div_cancel_left₀ _ he.ne']

def first (f g : BiPoly) (e σ : ℝ) := shot f g σ (lower A.α) (height A.α e)

theorem passage_result (he : 0 < e) (hf : field f g = lens A.c A.pos A.α A.M e)
    (hσ : σ ∈ signs) (hy : Follows (A.motion b e) 0 3 r y)
    (hs : ∀ t ∈ Icc (0:ℝ) 3, A.valid b e t (y t))
    (ho : ∀ t ∈ Icc (0:ℝ) 3, 0 < σ*(1-e/(b+e*y t)*A.M)) :
    A.first f g e σ (b/e+r) = b/e+y 3 ∧
      ∃ u v, height A.α e u = b/e+r ∧ Passage f g σ (lower A.α) u v := by
  have hp := A.passage he hf hσ hy hs ho
  have h₀ := A.height_position he (hs 0 (by norm_num))
  rw [hy.1] at h₀
  have h₁ := A.height_position he (hs 3 (by norm_num))
  exact ⟨by rw [first,← h₀,shot_eq (lower_regular A.positive he).1 hp.flight,h₁],_,_,h₀,hp⟩

theorem sign_choice (hM : A.M ∉ Icc l u) :
    ∃ σ ∈ signs, ∀ z ∈ Ioo l u, 0 < σ*(z-A.M) := by
  rcases lt_or_ge A.M l with h | h
  · exact ⟨1,by simp [signs],fun z hz => by rw [one_mul]; exact sub_pos.mpr (h.trans hz.1)⟩
  · have hm : u < A.M := lt_of_not_ge fun hn => hM ⟨h,hn⟩
    exact ⟨-1,by simp [signs],fun z hz => by rw [neg_one_mul,neg_sub]; exact sub_pos.mpr (hz.2.trans hm)⟩

theorem bounded_passages (hl : 0 < l) (hM : A.M ∉ Icc l u)
    (hT : ScalarBracket (target A.p A.pos A.α A.M) (univ ×ˢ Ioo l u) I T)
    (hσ : σ ∈ signs) (ho : ∀ z ∈ Ioo l u, 0 < σ*(z-A.M)) (hε : 0 < ε) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ f g, field f g = lens A.c A.pos A.α A.M e →
      ∀ h ∈ Icc I.1 I.2, |A.first f g e σ h - T h| < ε ∧
      ∃ u v, height A.α e u = h ∧ Passage f g σ (lower A.α) u v := by
  have hTc : ContinuousOn T (Icc I.1 I.2) := by
    simpa only [id_eq,sub_add_cancel] using hT.1.2.1.fun_add continuousOn_id
  have hev : ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ h ∈ Icc I.1 I.2,
      ∃ y, Follows (A.motion 0 e) 0 3 h y ∧ dist (y 3) (T h) < ε ∧
      ∀ t ∈ Icc (0:ℝ) 3, A.valid 0 e t (y t) ∧ y t ∈ Ioo l u := by
    have hall : ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ h ∈ Icc I.1 I.2, h ∈ Icc I.1 I.2 →
        ∃ y, Follows (A.motion 0 e) 0 3 h y ∧ dist (y 3) (T h) < ε ∧
        ∀ t ∈ Icc (0:ℝ) 3, A.valid 0 e t (y t) ∧ y t ∈ Ioo l u := by
      apply filter_uniform isCompact_Icc
      intro r hr
      obtain ⟨x,hx,h₁,hx'⟩ := hT.2 _ hr
      have hc := eventually_nhdsWithin_iff.mp
        ((hTc r hr).tendsto.eventually (Metric.ball_mem_nhds (T r) (half_pos hε)))
      filter_upwards [A.low_track hl hM hx hx' (half_pos hε),tendsto_snd.eventually hc]
        with z ⟨y,hy,hh⟩ hz h
      refine ⟨y,hy,?_,fun s hs => ⟨(hh s hs).2.2,(hh s hs).2.1.2⟩⟩
      have ht := (hh 3 (by norm_num)).1
      rw [along,ramp_right (by norm_num),h₁] at ht
      exact (dist_triangle _ (T r) _).trans_lt
        ((add_lt_add ht (by rw [dist_comm]; exact Metric.mem_ball.mp (hz h))).trans_eq
          (add_halves _))
    exact hall.mono fun _ h r hr => h _ hr hr
  filter_upwards [hev,self_mem_nhdsWithin] with e h he f g hf r hr
  have he' : 0 < e := he
  obtain ⟨y,hy,hε',hs⟩ := h r hr
  have hh (t) (ht : t ∈ Icc (0:ℝ) 3) :
      0 < σ*(1-e/(0+e*y t)*A.M) := by
    have ht' := (hs t ht).2
    have hp := hl.trans ht'.1
    rw [zero_add,div_mul_eq_div_div,div_self he'.ne',one_div,
      show 1-(y t)⁻¹*A.M = (y t-A.M)/y t by field_simp,← mul_div_assoc]
    exact div_pos (ho _ ht') hp
  have hp := A.passage_result he' hf hσ hy (fun t ht => (hs t ht).1) hh
  simp only [zero_div,zero_add] at hp
  exact ⟨by rw [hp.1,← Real.dist_eq]; exact hε',hp.2⟩

theorem bounded (href : Reference A.p A.pos A.α A.M I T) (hε : 0 < ε) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ f g, field f g = lens A.c A.pos A.α A.M e →
      ∃ σ R, SectionMap f g (lower A.α) (height A.α e) σ (Icc I.1 I.2) R ∧
        (∀ h ∈ Icc I.1 I.2, 0 < σ*(if A.pos then 1 else h-A.M)) ∧
        (∀ h ∈ Icc I.1 I.2, |R h-T h| < ε) ∧ Bracket (fun h => R h - h) I := by
  obtain ⟨l,u,hl,_,hM,hT⟩ := href
  have hm : StrictMonoOn T (Icc I.1 I.2) :=
    Scalar.bracket_order (fun _ hc hs => A.reference_regular hM hc hs continuous_id') hT
  have hab := hT.1.1
  have h₀ := left_mem_Icc.mpr hab.le
  have h₁ := right_mem_Icc.mpr hab.le
  have ht := hm h₀ h₁ hab
  obtain ⟨σ,hσ,ho⟩ := A.sign_choice hM
  obtain ⟨δ,hδ,hbr⟩ := stable_bracket hT.1
  let η := min ε (min δ ((T I.2-T I.1)/2))
  have hη : 0 < η := lt_min hε (lt_min hδ (half_pos (sub_pos.mpr ht)))
  filter_upwards [A.bounded_passages hl hM hT hσ ho hη,self_mem_nhdsWithin] with e h he f g hf
  let R := A.first f g e σ
  have hs (r) (hr : r ∈ Icc I.1 I.2) := h _ _ hf r hr
  have hlt : R I.1 < R I.2 := by
    have hle : η ≤ (T I.2-T I.1)/2 := (min_le_right _ _).trans (min_le_right _ _)
    unfold R
    linarith [(abs_lt.mp (hs _ h₀).1).2,(abs_lt.mp (hs _ h₁).1).1]
  have hR := section_of_passages (lower_regular A.positive he) hσ hab
    (fun _ hr => (hs _ hr).2) hlt
  refine ⟨σ,R,hR,?_,fun _ hr => (hs _ hr).1.trans_le (min_le_left _ _),
    hbr R hR.2.2.1.continuousOn (fun _ hr => (hs _ hr).1.trans_le
      ((min_le_right _ _).trans (min_le_left _ _)))⟩
  intro r hr
  obtain ⟨x,hx,_,hx'⟩ := hT.2 r hr
  have hu := (hx' 0 (by norm_num)).2
  rw [hx.1] at hu
  have hn := ho r hu
  split
  next hpos =>
    rw [A.unshifted hpos,sub_zero] at hn
    rw [mul_one]
    exact pos_of_mul_pos_left hn (hl.trans hu.1).le
  next => exact hn

end Frame

theorem boundedLift : BoundedLift := by
  intro p pos r c α M I T _ hd hm hr ε hε
  exact (Frame.mk p pos α M r c hm hd).bounded hr hε

end
end SmalePugh.Proof.Lens
end

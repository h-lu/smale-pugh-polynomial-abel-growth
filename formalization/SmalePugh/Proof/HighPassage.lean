module

public import SmalePugh.Proof.HighReturn
import Mathlib.Tactic.Linarith

/-!
# High returns on compact intervals of positive levels
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Lens.Frame
open Support Support.Lens Support.Flow Support.Planar
@[expose] public section

variable (A : Frame) {a b ε e : ℝ}

theorem high_track (hb : b ∈ Ioo 0 (peak A.α)) (hε : 0 < ε) :
    ∀ᶠ z in 𝓝[>] (0:ℝ) ×ˢ 𝓝 b, ∃ y, Follows (A.motion z.2 z.1) 0 3 0 y ∧
      dist (y 3) (A.variation b) < ε ∧
      ∀ t ∈ Icc (0:ℝ) 3, A.valid z.2 z.1 t (y t) := by
  have hc := A.drive_cont (Ioo_subset_Ico_self hb)
  have ht : Tendsto (fun z => z.1) (𝓝[>] (0:ℝ) ×ˢ 𝓝 b) (𝓝 0) :=
    tendsto_fst.mono_right nhdsWithin_le_nhds
  have h := A.follow_limit (B := Prod.snd) (E := Prod.fst) (l := 𝓝[>] (0:ℝ) ×ˢ 𝓝 b)
    (A.signal_follows (Ioo_subset_Ico_self hb)) isOpen_univ (fun _ _ => trivial)
    (fun _ _ _ => Scalar.regular_const hc) (Scalar.regular_const hc).1
    (fun z _ => A.high_limit hb (tendsto_snd.comp tendsto_fst) (ht.comp tendsto_fst)
      (continuous_fst.continuousAt.tendsto.comp tendsto_snd)
      (continuous_snd.continuousAt.tendsto.comp tendsto_snd)) tendsto_const_nhds hε
  filter_upwards [h] with z ⟨y,hy,hh⟩
  exact ⟨y,hy,(hh 3 (by norm_num)).1,fun t ht => (hh t ht).2.2⟩

theorem high_sign {y : ℝ → ℝ} (hy : Follows (A.motion b e) 0 3 0 y)
    (hs : ∀ t ∈ Icc (0:ℝ) 3, A.valid b e t (y t)) (hm : e*A.M < b) :
    ∀ t ∈ Icc (0:ℝ) 3, 0 < 1*(1-e/(b+e*y t)*A.M) := by
  let F (t : ℝ) := 1-e/(b+e*y t)*A.M
  have hc : ContinuousOn F (Icc 0 3) := by
    have h := hy.2.1
    rw [uIcc_of_le (by norm_num)] at h
    exact continuousOn_const.sub ((continuousOn_const.div
      (continuousOn_const.add (continuousOn_const.mul h))
      (fun t ht => (hs t ht).1.1.ne')).mul continuousOn_const)
  have h₀ : 0 < F 0 := by
    have h := (hs 0 (by norm_num)).1.1
    dsimp only [F]
    rw [div_mul_eq_mul_div]
    exact sub_pos.mpr ((div_lt_one h).mpr (by simpa [hy.1]))
  intro t ht
  rw [one_mul]
  by_contra! he
  obtain ⟨s,hs',hh⟩ := intermediate_value_Icc' ht.1
    (hc.mono (Icc_subset_Icc_right ht.2)) (show (0:ℝ) ∈ Icc (F t) (F 0) from ⟨he,h₀.le⟩)
  exact (hs s (Icc_subset_Icc_right ht.2 hs')).2.1 hh

theorem high_passages (ha : 0 < a) (hb : b < peak A.α) (hε : 0 < ε) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ f g, field f g = lens A.c A.pos A.α A.M e →
      ∀ r ∈ Icc a b, |A.first f g e 1 (r/e) - r/e - A.variation r| < ε ∧
        ∃ u v, height A.α e u = r/e ∧ Passage f g 1 (lower A.α) u v := by
  have hsub : Icc a b ⊆ Ioo 0 (peak A.α) := fun _ h => ⟨ha.trans_le h.1,h.2.trans_lt hb⟩
  have hm : ∀ᶠ e in 𝓝[>] (0:ℝ), e*A.M < a := by
    have h := (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)) (a := 0))).mul_const A.M
    exact h.eventually (gt_mem_nhds (by simpa using ha))
  have hev : ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ r ∈ Icc a b,
      ∃ y, Follows (A.motion r e) 0 3 0 y ∧ dist (y 3) (A.variation r) < ε ∧
        ∀ t ∈ Icc (0:ℝ) 3, A.valid r e t (y t) := by
    apply filter_uniform isCompact_Icc
    intro r hr
    have hu := hsub hr
    have hc := A.variation_cont.continuousAt
      (mem_of_superset (Ioo_mem_nhds hu.1 hu.2) Ioo_subset_Ico_self)
    filter_upwards [A.high_track hu (half_pos hε),tendsto_snd.eventually
        (hc.tendsto.eventually (Metric.ball_mem_nhds _ (half_pos hε)))]
      with z ⟨y,hy,hy',hs⟩ hz
    exact ⟨y,hy,(dist_triangle _ (A.variation r) _).trans_lt
      ((add_lt_add hy' (by rw [dist_comm]; exact Metric.mem_ball.mp hz)).trans_eq
        (add_halves _)),hs⟩
  filter_upwards [hev,hm,self_mem_nhdsWithin] with e h he he' f g hf r hr
  obtain ⟨y,hy,hy',hs⟩ := h r hr
  have hp := A.passage_result he' hf (show (1:ℝ) ∈ signs by simp [signs]) hy hs
    (A.high_sign hy hs (he.trans_le hr.1))
  rw [add_zero] at hp
  rw [hp.1,add_sub_cancel_left,← Real.dist_eq]
  exact ⟨hy',hp.2⟩

theorem high (ha : 0 < a) (hab : a < b) (hb : b < peak A.α) (hε : 0 < ε) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ f g, field f g = lens A.c A.pos A.α A.M e →
      ∃ R, SectionMap f g (lower A.α) (height A.α e) 1 (Icc (a/e) (b/e)) R ∧
        ∀ y ∈ Icc a b, |(R (y/e) - y/e) - A.variation y| < ε := by
  have hm : ∀ᶠ e in 𝓝[>] (0:ℝ), (A.variation a-A.variation b+2*ε)*e < b-a := by
    have h := (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)) (a := 0))).const_mul
      (A.variation a-A.variation b+2*ε)
    exact h.eventually (gt_mem_nhds (by simpa using sub_pos.mpr hab))
  filter_upwards [A.high_passages ha hb hε,hm,self_mem_nhdsWithin] with e h hm he f g hf
  have he' : 0 < e := he
  have hs := h _ _ hf
  refine ⟨A.first f g e 1,section_of_passages (lower_regular A.positive he')
    (by simp [signs]) (div_lt_div_of_pos_right hab he') ?_ ?_,fun y hy => (hs y hy).1⟩
  · intro y hy
    have hp := (hs (y*e) ⟨(div_le_iff₀ he').mp hy.1,(le_div_iff₀ he').mp hy.2⟩).2
    rwa [mul_div_cancel_right₀ _ he'.ne'] at hp
  · have h' := (lt_div_iff₀ he').mpr hm
    rw [sub_div] at h'
    change A.first f g e 1 (a/e) < A.first f g e 1 (b/e)
    linarith [(abs_lt.mp (hs a (left_mem_Icc.mpr hab.le)).1).2,
      (abs_lt.mp (hs b (right_mem_Icc.mpr hab.le)).1).1]

end
end SmalePugh.Proof.Lens.Frame
end

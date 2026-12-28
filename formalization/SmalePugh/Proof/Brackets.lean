module

public import SmalePugh.Proof.Tubes
public import SmalePugh.Proof.Circuits

/-!
# Disjoint intervals with strict opposite signs

Each side of an isolated graph admits a bracket for one sign of the
shift. Shrinking inside the open side makes the two sides disjoint.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof
open Support Support.Planar
@[expose] public section

theorem trim_bracket {F : ℝ → ℝ} {a b : ℝ} (h : Bracket F (a,b)) :
    ∃ I, Bracket F I ∧ Icc I.1 I.2 ⊆ Ioo a b := by
  obtain ⟨hab,hc,hs⟩ := h
  obtain ⟨m,ha,hb⟩ := exists_between (show a < b from hab)
  have hl : Tendsto F (𝓝[>] a) (𝓝 (F a)) :=
    (hc a (left_mem_Icc.mpr hab.le)).mono_left
      (by rw [nhdsWithin_Icc_eq_nhdsGE hab]; exact nhdsWithin_mono _ Ioi_subset_Ici_self)
  have hr : Tendsto F (𝓝[<] b) (𝓝 (F b)) :=
    (hc b (right_mem_Icc.mpr hab.le)).mono_left
      (by rw [nhdsWithin_Icc_eq_nhdsLE hab]; exact nhdsWithin_mono _ Iio_subset_Iic_self)
  obtain ⟨x,hx,hxb⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT ha)).and
    ((hl.mul_const (F b)).eventually (gt_mem_nhds hs))).exists
  obtain ⟨y,hy,hxy⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT hb)).and
    ((hr.const_mul (F x)).eventually (gt_mem_nhds hxb))).exists
  have hsub := Icc_subset_Ioo hx.1 hy.2
  exact ⟨(x,y),⟨hx.2.trans hy.1,hc.mono (hsub.trans Ioo_subset_Icc_self),hxy⟩,hsub⟩

namespace Scalar
variable {a b r s : ℝ} {F : RHS} {U : Set (ℝ × ℝ)} {V : Set ℝ} {T : ℝ × ℝ → ℝ}

def oriented (plus : Bool) (δ : ℝ) := if plus then δ else -δ
def side (right : Bool) (r : ℝ) := if right then Ioi r else Iio r

theorem continuity_sign (hc : Continuous T) (he : T (r,0) = r)
    (hm : StrictMono fun δ => T (r,δ)) (hs : T (s,0) ≠ s) :
    ∃ plus, ∀ᶠ δ in 𝓝[>] (0:ℝ), let d := oriented plus δ
      (T (r,d)-r)*(T (s,d)-s) < 0 := by
  rcases hs.lt_or_gt with h | h
  · refine ⟨true,?_⟩
    have ht : Tendsto (fun δ => T (s,δ)) (𝓝[>] (0:ℝ)) (𝓝 (T (s,0))) :=
      (hc.tendsto _).comp (tendsto_const_nhds.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds))
    filter_upwards [self_mem_nhdsWithin,ht (gt_mem_nhds h)] with δ hδ hs
    exact mul_neg_of_pos_of_neg (sub_pos.mpr (he.symm.trans_lt (hm (show 0 < δ from hδ)))) (sub_neg.mpr hs)
  · refine ⟨false,?_⟩
    have hneg : Tendsto (fun x : ℝ => -x) (𝓝[>] 0) (𝓝 0) :=
      by simpa using (continuous_neg.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    have ht : Tendsto (fun δ => T (s,-δ)) (𝓝[>] (0:ℝ)) (𝓝 (T (s,0))) :=
      (hc.tendsto _).comp (tendsto_const_nhds.prodMk_nhds hneg)
    filter_upwards [self_mem_nhdsWithin,ht (lt_mem_nhds h)] with δ hδ hs
    exact mul_neg_of_neg_of_pos (sub_neg.mpr ((hm (neg_neg_of_pos (show 0 < δ from hδ))).trans_eq he))
      (sub_pos.mpr hs)

theorem oriented_limit (plus : Bool) :
    Tendsto (oriented plus) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (oriented plus) (𝓝 0) (𝓝 (oriented plus 0)) :=
    (show Continuous (oriented plus) by unfold oriented; cases plus <;> simp <;> fun_prop).continuousAt
  simpa only [oriented,neg_zero,ite_self] using h.mono_left (nhdsWithin_le_nhds (s := Ioi 0))

theorem trim_scalar (hc : Continuous T) (hab : a < b)
    (hs : Ioo a b ⊆ V) {δ : ℝ}
    (hg : ∀ t ∈ Icc a b, EndAt (shift F δ) U t (T (t,δ)))
    (h : (T (a,δ)-a)*(T (b,δ)-b) < 0) :
    ∃ I, Icc I.1 I.2 ⊆ V ∧ ∃ R, ScalarBracket (shift F δ) U I R := by
  have hb : Bracket (fun s => T (s,δ) - s) (a,b) :=
    ⟨hab,((hc.comp (continuous_id.prodMk continuous_const)).sub continuous_id).continuousOn,h⟩
  obtain ⟨I,hI,hsub⟩ := trim_bracket hb
  exact ⟨I,hsub.trans hs,_,hI,fun x hx => hg x (Ioo_subset_Icc_self (hsub hx))⟩

theorem one_side (hU : IsOpen U) (hF : AnalyticOnNhd ℝ (Function.uncurry F) U)
    (hr : IsolatedAt F U r) (hV : V ∈ 𝓝 r) (right : Bool) :
    ∃ plus, ∀ᶠ δ in 𝓝[>] (0:ℝ), ∃ I, Icc I.1 I.2 ⊆ V ∩ side right r ∧
      ∃ R, ScalarBracket (shift F (oriented plus δ)) U I R := by
  obtain ⟨T,hc,he,hm,hT⟩ := shifted_endpoints hU hF hr.1
  obtain ⟨K,hK,W,hW,hkw⟩ := mem_nhds_prod_iff.mp hT
  obtain ⟨ρ,hρ,hiso⟩ := hr.2
  obtain ⟨a,b,ha,hb,hI⟩ := small_interval
    (inter_mem (inter_mem hV hK) (Metric.ball_mem_nhds _ hρ))
  have hg (t) (ht : t ∈ Icc a b) (δ) (hδ : δ ∈ W) : EndAt (shift F δ) U t (T (t,δ)) :=
    hkw (show (t,δ) ∈ K ×ˢ W from ⟨(hI ht).1.2,hδ⟩)
  have hn (t) (ht : t ∈ Icc a b) (hne : t ≠ r) : T (t,0) ≠ t := by
    intro h
    have hh := hg t ht 0 (mem_of_mem_nhds hW)
    rw [h,shift_zero] at hh
    exact hne (hiso t (by simpa only [Metric.mem_ball,Real.dist_eq] using (hI ht).2) hh)
  have hab := ha.trans hb
  cases right
  · obtain ⟨plus,h⟩ := continuity_sign hc he hm (hn a (left_mem_Icc.mpr hab.le) ha.ne)
    refine ⟨plus,?_⟩
    filter_upwards [h,(oriented_limit plus) hW] with δ hd hδ
    have hs : Icc a r ⊆ Icc a b := Icc_subset_Icc_right hb.le
    exact trim_scalar (V := V ∩ side false r) hc ha (fun _ ht => ⟨(hI (hs (Ioo_subset_Icc_self ht))).1.1,ht.2⟩)
      (fun t ht => hg t (hs ht) _ hδ) (by rw [mul_comm]; exact hd)
  · obtain ⟨plus,h⟩ := continuity_sign hc he hm (hn b (right_mem_Icc.mpr hab.le) hb.ne')
    refine ⟨plus,?_⟩
    filter_upwards [h,(oriented_limit plus) hW] with δ hd hδ
    have hs := Icc_subset_Icc_left (b := b) ha.le
    exact trim_scalar (V := V ∩ side true r) hc hb (fun _ ht => ⟨(hI (hs (Ioo_subset_Icc_self ht))).1.1,ht.1⟩)
      (fun t ht => hg t (hs ht) _ hδ) hd

end Scalar
end
end SmalePugh.Proof
end

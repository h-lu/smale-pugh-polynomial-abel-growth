module

public import SmalePugh.Proof.LensVelocity

/-!
# The lower section and its two endpoint hits
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace SmalePugh.Proof.Lens
open Support Support.Lens Support.Flow Support.Planar
@[expose] public section

variable {α s c e : ℝ}

theorem lower_regular (hα : 0 < α) (he : 0 < e) :
    RegularSection (lower α) (height α e) := by
  let H := fun z => height α e (1/2,z)
  have h (z) (hz : z ∈ Ioo 0 (starZ α)) : AnalyticAt ℝ H z ∧ 0 < deriv H z := by
    have hp : ContDiffAt ℝ ω (fun y : ℝ => y^α) z :=
      contDiffAt_id.rpow_const_of_ne hz.1.ne'
    have hd := ((Real.hasDerivAt_rpow_const (p := α) (Or.inl hz.1.ne')).mul
      ((hasDerivAt_id' z).const_sub (k (1/2)))).div_const e
    refine ⟨((hp.mul ((contDiffAt_const (c := k (1/2))).sub contDiffAt_id)).div_const e).analyticAt,?_⟩
    have heq : deriv H z = _ := hd.deriv
    rw [heq, Real.rpow_sub hz.1,Real.rpow_one,k_mid]
    apply div_pos _ he
    have he' := mul_lt_mul_of_pos_left hz.2 (show 0 < 1+α by positivity)
    rw [star_eq hα] at he'
    have hpos := Real.rpow_pos_of_pos hz.1 α
    have h₀ := hz.1
    field_simp
    rw [zero_mul,zero_mul]
    exact mul_pos hpos (by linarith)
  have hm : StrictMonoOn H (Ioo 0 (starZ α)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (fun z hz => (h z hz).1.continuousAt.continuousWithinAt)
    exact fun z hz => (h z (interior_subset hz)).2
  refine ⟨?_,1/2,_,isOpen_Ioo,rfl,fun z hz => ⟨(h z hz).1,(h z hz).2.ne'⟩⟩
  rintro ⟨a,u⟩ ⟨(ha : a = 1/2),hu⟩ ⟨b,v⟩ ⟨(hb : b = 1/2),hv⟩ huv
  subst a b
  exact Prod.ext rfl (hm.injOn hu hv huv)

theorem edge_ends (hs : s = 0 ∨ s = 3) :
    edgeT s = 1/2 ∧ edgeZ s = 0 := by
  rcases hs with rfl | rfl
  · obtain ⟨h,h',_⟩ := edge_left (α := 1) (zero_le_one (α := ℝ))
    exact ⟨by rw [h,ramp_zero,sub_zero],h'⟩
  · obtain ⟨h,h',_⟩ := edge_right (α := 1) (s := 3) (by norm_num)
    exact ⟨by rw [h,ramp_right (by norm_num)]; norm_num,h'⟩

theorem point_lower (hα : 0 < α) (hs : s = 0 ∨ s = 3) (hc : c ∈ Ioo 0 (peak α)) :
    point α s c ∈ lower α := by
  obtain ⟨ht,hz⟩ := edge_ends hs
  refine ⟨?_,(point_inside hα s hc).2.1,?_⟩
  · change (point α s c).1 = 1/2
    simp only [point,ray,ht,sub_self,mul_zero,add_zero]
  · simp only [point,ray,hz,zero_sub]
    exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg (radius_mem hα s hc).1 (neg_neg_of_pos (star_pos hα)))

theorem edge_middle (hs : s ∈ Ioo (0:ℝ) 3) (h : edgeT s = 1/2) :
    edgeZ s = 1/4 := by
  rcases le_total s 1 with h₁ | h₁
  · rw [(edge_left (α := 1) h₁).1] at h
    linarith [ramp_pos hs.1]
  rcases le_total s 2 with h₂ | h₂
  · rw [(edge_top (α := 1) ⟨h₁,h₂⟩).2.1,h,k_mid]
  rw [(edge_right (α := 1) h₂).1] at h
  linarith [ramp_lt (show s-2 < 1 by linarith [hs.2])]

theorem point_avoids (hα : 0 < α) (hs : s ∈ Ioo (0:ℝ) 3) (hc : c ∈ Ioo 0 (peak α)) :
    point α s c ∉ closure (lower α) := by
  have hsub : closure (lower α) ⊆ ({1/2} : Set ℝ) ×ˢ Iic (starZ α) :=
    closure_minimal (fun _ h => ⟨h.1,h.2.2.le⟩) (isClosed_singleton.prod isClosed_Iic)
  intro h
  obtain ⟨ht,hz⟩ := hsub h
  have hr := (radius_mem hα s hc).1
  have ht' : edgeT s = 1/2 := by
    change (point α s c).1 = 1/2 at ht
    simp only [point,ray,add_eq_left,mul_eq_zero,hr.ne',false_or,sub_eq_zero] at ht
    exact ht
  change (point α s c).2 ≤ starZ α at hz
  simp only [point,ray,edge_middle hs ht',add_le_iff_nonpos_right] at hz
  exact (mul_pos hr (sub_pos.mpr (star_lt hα))).not_ge hz

end
end SmalePugh.Proof.Lens
end

module

public import SmalePugh.Proof.HighReturn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Horizontal chords of a superlevel set
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Lens
open Support Support.Lens Support.Flow
@[expose] public section

def profile (α z : ℝ) := z^α*(1/4-z)
def bottom (α b : ℝ) := (point α 0 b).2
def top (α b : ℝ) := (point α (3/2) b).2
def width (α b z : ℝ) := Real.sqrt (1/4-z-b/z^α)
def left (α b z : ℝ) := 1/2-width α b z
def right (α b z : ℝ) := 1/2+width α b z

variable {α b z t s : ℝ}

@[fun_prop] theorem profile_cont (hα : 0 < α) : Continuous (profile α) :=
  (Real.continuous_rpow_const hα.le).mul (continuous_const.sub continuous_id')

theorem profile_deriv (α : ℝ) (hz : 0 < z) :
    HasDerivAt (profile α) (z^(α-1)*(α/4-(1+α)*z)) z := by
  convert ((hasDerivAt_id' z).rpow_const (p := α) (Or.inl hz.ne')).mul
    ((hasDerivAt_id' z).const_sub (1/4)) using 1
  · rfl
  rw [Real.rpow_sub hz,Real.rpow_one]
  field_simp
  ring

theorem profile_inc (hα : 0 < α) : StrictMonoOn (profile α) (Icc 0 (starZ α)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (profile_cont hα).continuousOn
  rw [interior_Icc]
  intro z hz
  rw [(profile_deriv _ hz.1).deriv,← star_eq hα]
  exact mul_pos (Real.rpow_pos_of_pos hz.1 _) (sub_pos.mpr (mul_lt_mul_of_pos_left hz.2
    (by positivity)))

theorem profile_dec (hα : 0 < α) : StrictAntiOn (profile α) (Ici (starZ α)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici _) (profile_cont hα).continuousOn
  rw [interior_Ici]
  intro z hz
  have hp := (star_pos hα).trans hz
  rw [(profile_deriv _ hp).deriv,← star_eq hα]
  exact mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hp _) (sub_neg.mpr
    (mul_lt_mul_of_pos_left hz (by positivity)))

theorem profile_le (hα : 0 < α) (hz : 0 ≤ z) : profile α z ≤ peak α := by
  rcases le_total z (starZ α) with h | h
  · exact (profile_inc hα).monotoneOn ⟨hz,h⟩ (right_mem_Icc.mpr (star_pos hα).le) h
  exact (profile_dec hα).antitoneOn (mem_Ici.mpr le_rfl) h h

theorem bottom_spec (hα : 0 < α) (hb : b ∈ Ioo 0 (peak α)) :
    bottom α b ∈ Ioo 0 (starZ α) ∧ profile α (bottom α b) = b := by
  have h := point_lower hα (Or.inl rfl) hb
  refine ⟨h.2,?_⟩
  have he : level α (point α 0 b) = b := (radius_spec hα 0 (Ioo_subset_Icc_self hb)).2
  rw [level,show (point α 0 b).1 = 1/2 from h.1,k_mid] at he
  exact he

theorem top_spec (hα : 0 < α) (hb : b ∈ Ioo 0 (peak α)) :
    top α b ∈ Ioo (starZ α) (1/4) ∧ profile α (top α b) = b := by
  obtain ⟨ht,hz,_⟩ := edge_top (α := α) (s := 3/2) (by norm_num)
  rw [show (3:ℝ)/2-1 = 1/2 by norm_num,ramp_half] at ht
  rw [ht,k_mid] at hz
  have he : (point α (3/2) b).1 = 1/2 := by
    simp only [point,ray,ht,sub_self,mul_zero,add_zero]
  have h := (point_inside hα (3/2) hb).2.2
  have hl : level α (point α (3/2) b) = b := (radius_spec hα _ (Ioo_subset_Icc_self hb)).2
  rw [level,he,k_mid] at hl
  rw [he,k_mid] at h
  refine ⟨⟨?_,h⟩,hl⟩
  simp only [top,point,ray,hz]
  exact lt_add_of_pos_right _ (mul_pos (radius_mem hα _ hb).1 (sub_pos.mpr (star_lt hα)))

theorem point_closed (hα : 0 < α) (hb : b ∈ Ioo 0 (peak α)) :
    point α 3 b = point α 0 b := by
  apply (lower_regular hα one_pos).1 (point_lower hα (Or.inr rfl) hb)
    (point_lower hα (Or.inl rfl) hb)
  change level α (point α 3 b) / 1 = level α (point α 0 b) / 1
  rw [(radius_spec hα 3 (Ioo_subset_Icc_self hb)).2,(radius_spec hα 0 (Ioo_subset_Icc_self hb)).2]

theorem profile_gt (hα : 0 < α) (hb : b ∈ Ioo 0 (peak α)) (hz : 0 ≤ z) :
    b < profile α z ↔ z ∈ Ioo (bottom α b) (top α b) := by
  obtain ⟨hl,hl'⟩ := bottom_spec hα hb
  obtain ⟨hu,hu'⟩ := top_spec hα hb
  rcases le_total z (starZ α) with h | h
  · nth_rw 1 [← hl']
    rw [(profile_inc hα).lt_iff_lt (Ioo_subset_Icc_self hl) ⟨hz,h⟩]
    exact ⟨fun h' => ⟨h',h.trans_lt hu.1⟩,fun h' => h'.1⟩
  nth_rw 1 [← hu']
  rw [(profile_dec hα).lt_iff_gt (mem_Ici.mpr hu.1.le) (mem_Ici.mpr h)]
  exact ⟨fun h' => ⟨hl.2.trans_le h,h'⟩,fun h' => h'.2⟩

theorem chord_mem (hb : 0 < b) (hz : 0 < z) :
    0 < left α b z ∧ left α b z ≤ right α b z ∧ right α b z < 1 := by
  have h : width α b z < 1/2 := by
    rw [width,Real.sqrt_lt' (by norm_num)]
    linarith [div_pos hb (Real.rpow_pos_of_pos hz α)]
  have hn : 0 ≤ width α b z := Real.sqrt_nonneg _
  unfold left right
  exact ⟨by linarith,by linarith,by linarith⟩

theorem chord_iff (hz : 0 < z) :
    b < z^α*(k t-z) ↔ t ∈ Ioo (left α b z) (right α b z) := by
  have hp := Real.rpow_pos_of_pos hz α
  rw [← div_lt_iff₀' hp,k_square,show b/z^α < 1/4-(t-1/2)^2-z ↔
    (t-1/2)^2 < 1/4-z-b/z^α by constructor <;> intro <;> linarith,
    ← Real.sqrt_lt_sqrt_iff (sq_nonneg _),Real.sqrt_sq_eq_abs]
  simp only [mem_Ioo,left,right,width,abs_lt]
  constructor <;> rintro ⟨h,h'⟩ <;> constructor <;> linarith

theorem width_zero (hz : 0 < z) (h : profile α z ≤ b) : width α b z = 0 := by
  apply Real.sqrt_eq_zero_of_nonpos
  rw [sub_nonpos,le_div_iff₀' (Real.rpow_pos_of_pos hz α)]
  exact h

theorem width_eq {x : Plane} (hz : 0 < x.2) (h : level α x = b) :
    width α b x.2 = |x.1-1/2| := by
  rw [width,← h,level,mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hz _).ne',k_square,
    show 1/4-x.2-(1/4-(x.1-1/2)^2-x.2) = (x.1-1/2)^2 by ring,Real.sqrt_sq_eq_abs]

theorem point_left (hα : 0 < α) (hb : b ∈ Ioo 0 (peak α)) (hs : s ≤ 3/2) :
    (point α s b).1 = left α b (point α s b).2 := by
  have he : edgeT s ≤ 1/2 := by
    rcases le_total s 1 with h | h
    · rw [(edge_left (α := α) h).1]; linarith [(ramp_mem s).1]
    rw [(edge_top (α := α) ⟨h,by linarith⟩).1]
    exact (ramp_mono (show s-1 ≤ 1/2 by linarith)).trans_eq ramp_half
  have h : (point α s b).1 ≤ 1/2 := add_le_of_nonpos_right
    (mul_nonpos_of_nonneg_of_nonpos (radius_mem hα s hb).1.le (sub_nonpos.mpr he))
  rw [left,width_eq (point_inside hα s hb).2.1 (radius_spec hα s (Ioo_subset_Icc_self hb)).2,
    abs_of_nonpos (sub_nonpos.mpr h)]
  ring

theorem point_right (hα : 0 < α) (hb : b ∈ Ioo 0 (peak α)) (hs : 3/2 ≤ s) :
    (point α s b).1 = right α b (point α s b).2 := by
  have he : 1/2 ≤ edgeT s := by
    rcases le_total 2 s with h | h
    · rw [(edge_right (α := α) h).1]; linarith [(ramp_mem (s-2)).2]
    rw [(edge_top (α := α) ⟨by linarith,h⟩).1]
    exact ramp_half.symm.trans_le (ramp_mono (show 1/2 ≤ s-1 by linarith))
  have h : 1/2 ≤ (point α s b).1 := le_add_of_nonneg_right
    (mul_nonneg (radius_mem hα s hb).1.le (sub_nonneg.mpr he))
  rw [right,width_eq (point_inside hα s hb).2.1 (radius_spec hα s (Ioo_subset_Icc_self hb)).2,
    abs_of_nonneg (sub_nonneg.mpr h)]
  ring

theorem width_cont (α b : ℝ) (hz : 0 < z) : ContinuousAt (width α b) z :=
  (continuousAt_const.sub continuousAt_id |>.sub
    (continuousAt_const.div (continuousAt_id.rpow_const (Or.inl hz.ne'))
      (Real.rpow_pos_of_pos hz α).ne')).sqrt

end
end SmalePugh.Proof.Lens
end

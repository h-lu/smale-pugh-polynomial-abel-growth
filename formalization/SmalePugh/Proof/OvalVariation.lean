module

public import SmalePugh.Proof.GreenChord
public import SmalePugh.Proof.HighPassage
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

/-!
# The Green formula and the large returns

Positive levels allow us to do the entire Fubini argument on a compact
rectangle away from the singular edge, including both critical heights.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
namespace SmalePugh.Proof.Lens
open Support Support.Lens Support.Flow
@[expose] public section

variable {α b t z : ℝ}

def cut (α b : ℝ) (F : ℝ → ℝ → ℝ) (t z : ℝ) :=
  if b < z^α*(k t-z) then F t z else 0

theorem vertical_cut (hα : 0 < α) (hb : b ∈ Ioo 0 (peak α)) (ht : t ∈ Icc (0:ℝ) 1)
    (F : ℝ → ℝ → ℝ) :
    (∫ z in (0:ℝ)..k t, cut α b F t z) =
      ∫ z in Icc (bottom α b) (top α b), cut α b F t z := by
  let U := {z | b < z^α*(k t-z)}
  have hm : MeasurableSet U :=
    (isOpen_lt continuous_const ((Real.continuous_rpow_const hα.le).mul
      (continuous_const.sub continuous_id'))).measurableSet
  have he : cut α b F t = U.indicator (F t) := by
    funext z
    simp only [cut,U,indicator_apply,mem_ofPred_eq]
  rw [intervalIntegral.integral_of_le (k_nonneg ht),← integral_Icc_eq_integral_Ioc,
    he,setIntegral_indicator hm,setIntegral_indicator hm]
  have hu : Icc 0 (k t) ∩ U = Icc (bottom α b) (top α b) ∩ U := by
    ext z
    refine ⟨fun h => ⟨?_,h.2⟩,fun h => ⟨?_,h.2⟩⟩
    · apply Ioo_subset_Icc_self
      rw [← profile_gt hα hb h.1.1]
      exact lt_of_lt_of_le h.2 (mul_le_mul_of_nonneg_left
        (sub_le_sub (show k t ≤ 1/4 by rw [k_square]; exact sub_le_self _ (sq_nonneg _)) le_rfl) (Real.rpow_nonneg h.1.1 _))
    · have hp := (bottom_spec hα hb).1.1.trans_le h.1.1
      exact ⟨hp.le,(sub_pos.mp (pos_of_mul_pos_right
        (hb.1.trans (show b < z^α*(k t-z) from h.2))
        (Real.rpow_nonneg hp.le _))).le⟩
  rw [hu]

theorem horizontal_cut (hb : 0 < b) (hz : 0 < z) (F : ℝ → ℝ → ℝ) :
    (∫ t in Icc (0:ℝ) 1, cut α b F t z) =
      ∫ t in left α b z..right α b z, F t z := by
  obtain ⟨hl,h,hr⟩ := chord_mem (α := α) hb hz
  have he : (fun t => cut α b F t z) =
      (Ioo (left α b z) (right α b z)).indicator (fun t => F t z) := by
    funext t
    simp only [cut,chord_iff hz,indicator_apply]
  have hs : Ioo (left α b z) (right α b z) ⊆ Icc 0 1 :=
    Ioo_subset_Icc_self.trans (Icc_subset_Icc hl.le hr.le)
  rw [he,setIntegral_indicator measurableSet_Ioo,inter_eq_right.mpr hs,
    intervalIntegral.integral_of_le h,integral_Ioc_eq_integral_Ioo]

theorem integral_cut (hα : 0 < α) (hb : b ∈ Ioo 0 (peak α)) (F : ℝ → ℝ → ℝ)
    (hc : ∀ t z : ℝ, 0 < z → ContinuousAt (Function.uncurry F) (t,z)) :
    (∫ t in (0:ℝ)..1, ∫ z in (0:ℝ)..k t, cut α b F t z) = chords α b F := by
  let I : Set ℝ := Icc 0 1
  let J := Icc (bottom α b) (top α b)
  let U := {x : Plane | b < level α x}
  have hm : MeasurableSet U := (isOpen_lt continuous_const (level_cont hα.le)).measurableSet
  have hp (z) (hz : z ∈ J) := (bottom_spec hα hb).1.1.trans_le hz.1
  have hi : Integrable (Function.uncurry (cut α b F))
      ((volume.restrict I).prod (volume.restrict J)) := by
    have he : Function.uncurry (cut α b F) = U.indicator (Function.uncurry F) := by
      funext x
      simp only [Function.uncurry,U,indicator_apply,mem_ofPred_eq,cut,level]
    rw [he,Measure.prod_restrict]
    have h : ContinuousOn (Function.uncurry F) (I ×ˢ J) :=
      fun x hx => (hc x.1 x.2 (hp _ hx.2)).continuousWithinAt
    exact (h.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).indicator hm
  rw [intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc,
    chords,intervalIntegral.integral_of_le (bottom_lt hα hb).le,← integral_Icc_eq_integral_Ioc]
  exact (setIntegral_congr_fun measurableSet_Icc (fun _ ht => vertical_cut hα hb ht F)).trans
    ((integral_integral_swap hi).trans
      (setIntegral_congr_fun measurableSet_Icc (fun z hz => horizontal_cut hb.1 (hp z hz) F)))

theorem oval_eq (c : Coefficients) (hα : 0 < α) (hb : b ∈ Ioo 0 (peak α)) :
    oval c α b = -chords α b (density α c.R₀ c.S₀) :=
  congrArg Neg.neg (integral_cut hα hb (density α c.R₀ c.S₀)
    (fun t _ hz => density_cont _ _ _ hz t))

theorem Frame.variation_eq (A : Frame) (hb : b ∈ Ioo 0 (peak A.α)) :
    A.variation b = oval A.c A.α b :=
  (A.variation_chords hb).trans (oval_eq _ A.positive hb).symm

theorem ovalVariation : OvalVariation := by
  intro p pos r c α M hd hm
  let A := Frame.mk p pos α M r c hm hd
  constructor
  · apply A.variation_limit.congr'
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (peak_pos A.positive))] with z hz hu
    exact A.variation_eq ⟨hz,hu⟩
  intro a b ha hab hb ε hε
  filter_upwards [A.high ha hab hb hε] with e h f g hf
  obtain ⟨R,hR,hr⟩ := h f g hf
  refine ⟨R,hR,fun y hy => ?_⟩
  have he := hr y hy
  rw [A.variation_eq ⟨ha.trans_le hy.1,hy.2.trans_lt hb⟩] at he
  exact he

end
end SmalePugh.Proof.Lens
end

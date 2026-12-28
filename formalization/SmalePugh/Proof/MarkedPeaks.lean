module

public import SmalePugh.Proof.PeakMass
import Mathlib.Tactic.Linarith

/-!
# Polynomial peaks with assigned signed mass at the four sites
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Nodes
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Gaps Kinetics Polynomial

variable {g : Polynomial ℝ} {s : Sites} {y : Bool → ℝ}

theorem Marks.left (h : Marks g s y) : y true ∈ Ioo 0 s.cut := by
  simpa only [edge,ite_true,uIoo_of_lt s.hc.1] using h.between true

theorem Marks.right (h : Marks g s y) : y false ∈ Ioo s.cut 1 := by
  simpa only [edge,Bool.false_eq_true,ite_false,uIoo_of_gt s.hc.2] using h.between false

theorem Marks.inside (h : Marks g s y) (j : Bool) : y j ∈ Ioo (0:ℝ) 1 := by
  cases j
  · exact ⟨s.hc.1.trans h.right.1,h.right.2⟩
  exact ⟨h.left.1,h.left.2.trans s.hc.2⟩

theorem Marks.apart (h : Marks g s y) (j : Bool) (i : Tag) : y j ≠ s.x i := by
  have hh : s.x (i.1,i.2) - y i.2 ≠ 0 := right_ne_zero_of_mul (h.order i.1 i.2).ne'
  rintro he
  have ht := s.other_side (i := i) (j := j) (he ▸ uIoo_subset_uIcc_self (h.between j))
  exact hh (by rw [Prod.mk.eta,ht,he,sub_self])

def Sites.vanish (s : Sites) := rootsOn s.x Finset.univ

theorem Sites.vanish_ne {t : ℝ} (hs : ∀ i, t ≠ s.x i) : s.vanish.eval t ≠ 0 := by
  rw [vanish,rootsOn_eval]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (hs i)

theorem Sites.vanish_split (s : Sites) (i : Tag) :
    ∃ V : Polynomial ℝ, s.vanish = (X-C (s.x i))*V ∧ V.eval (s.x i) ≠ 0 := by
  refine ⟨_,?_,rootsOn_nonzero s.inj i⟩
  exact (Finset.mul_prod_erase _ (fun j => X - C (s.x j)) (Finset.mem_univ i)).symm

theorem damp_peak {P : Polynomial ℝ} {c : ℝ} (hc : c ∈ Ioo (0:ℝ) 1) {U : Set ℝ}
    (ho : IsOpen U) (hu : c ∈ U) :
    ∃ n : ℕ, ∀ t ∈ unitSeg, 1 < (P * cap c ^ n).eval t → t ∈ U := by
  have hh : ∀ᶠ n : ℕ in atTop, ∀ t ∈ unitSeg \ U,
      |P.eval t| * (cap c).eval t ^ n < 1 := by
    apply filter_uniform (isCompact_Icc.diff ho)
    rintro t ⟨ht,hn⟩
    have he : t ≠ c := by rintro rfl; exact hn hu
    have hq := (cap_bound hc ht).1
    have hz := (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le (cap_strict he)).const_mul |P.eval t|
    rw [mul_zero] at hz
    obtain ⟨k,hk⟩ := (hz.eventually (gt_mem_nhds zero_lt_one)).exists
    have hp : Continuous (fun t => |P.eval t| * (cap c).eval t ^ k) := by fun_prop
    filter_upwards [tendsto_fst.eventually (eventually_ge_atTop k),
      tendsto_snd.eventually (hp.continuousAt.eventually (gt_mem_nhds hk)),
      tendsto_snd.eventually ((cap c).continuous.continuousAt.eventually (lt_mem_nhds hq))]
      with z hz hu' hv
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hv.le
      (show (cap c).eval z.2 ≤ 1 by rw [cap_eval]; exact sub_le_self _ (sq_nonneg _)) hz)
      (abs_nonneg _)) hu'
  obtain ⟨n,hn⟩ := hh.exists
  refine ⟨n,fun t ht he => by_contra fun hu' => ?_⟩
  rw [eval_mul,eval_pow] at he
  exact (hn t ⟨ht,hu'⟩).not_ge (he.le.trans (mul_le_mul_of_nonneg_right
    (le_abs_self _) (pow_nonneg (cap_bound hc ht).1.le _)))

structure Central (s : Sites) (g : Polynomial ℝ) (y a : ℝ) (T : Polynomial ℝ) : Prop where
  main : Focus g (s.vanish^2*T) a y
  nonneg : ∀ t ∈ unitSeg, 0 ≤ T.eval t
  boundary : T.eval 0 = 0 ∧ T.eval 1 = 0
  side : ∀ i, ∀ t ∈ unitSeg, 1 < (s.vanish^2*T).eval t → (s.x i-t)*(s.x i-y) > 0

theorem Marks.center (h : Marks g s y) (j : Bool) {a : ℝ} (ha : 0 < a*g.eval (y j)) :
    ∃ T, Central s g (y j) a T := by
  let c := y j
  have hc := h.inside j
  let U := {t : ℝ | 0 < a*g.eval t} ∩ ⋂ i, {t | 0 < (s.x i-t)*(s.x i-c)}
  have ho : IsOpen U := (isOpen_lt continuous_const (by fun_prop)).inter
    (isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const (by fun_prop))
  have hu : c ∈ U := ⟨ha,mem_iInter.mpr fun i =>
    mul_self_pos.mpr (sub_ne_zero.mpr (h.apart j i).symm)⟩
  let b := s.vanish.eval c ^ 2 * (c*(1-c))
  have hb : 0 < b := mul_pos (sq_pos_of_ne_zero (Sites.vanish_ne (h.apart j)))
    (mul_pos hc.1 (sub_pos.mpr hc.2))
  let A := C (2/b) * (X*(1-X))
  obtain ⟨k,hk⟩ := damp_peak (P := s.vanish^2*A) hc ho hu
  let T := A * cap c ^ k
  have hT (t) (ht : t ∈ unitSeg) : 0 ≤ T.eval t := by
    simp only [T,A,eval_mul,eval_sub,eval_pow,eval_one,eval_X,eval_C]
    exact mul_nonneg (mul_nonneg (by positivity)
      (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))) (pow_nonneg (cap_bound hc ht).1.le _)
  have he (t) (ht : t ∈ unitSeg) : 1 < (s.vanish^2*T).eval t → t ∈ U := by
    unfold T
    rw [← mul_assoc]
    exact hk t ht
  refine ⟨T,⟨hc,?_,fun t ht => ?_,fun t ht h' => (he t ht h').1⟩,hT,by simp [T,A],
    fun i t ht h' => mem_iInter.mp (he t ht h').2 i⟩
  · have hh : (s.vanish^2*T).eval c = 2 := by
      simp only [T,A,eval_mul,eval_pow,eval_sub,eval_one,eval_X,eval_C,cap_eval,sub_self,
        zero_pow (by decide : 2 ≠ 0),sub_zero,one_pow,mul_one]
      field_simp
      unfold b
      ring
    exact lt_of_lt_of_eq (by norm_num : (1:ℝ) < 2) hh.symm
  rw [eval_mul,eval_pow]
  exact mul_nonneg (sq_nonneg _) (hT t ht)

end
end SmalePugh.Proof.Nodes
end

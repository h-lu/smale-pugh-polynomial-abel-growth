module

public import SmalePugh.Proof.JetOrders
import Mathlib.Tactic.Linarith

/-!
# Classification of cubic centers, including the zero-length chart
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Cub
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Polynomial

theorem PQ_nonzero (x : Chart) (hx : x.valid) (hl : x 2 ≠ 0) : (x.P,x.Q) ≠ 0 := by
  intro h
  have hp : x.P = 0 := congrArg Prod.fst h
  have hq : x.Q = 0 := congrArg Prod.snd h
  have hv (a b c : ℝ) (he : primitive a b c = 0) : a = 0 := by
    have hd := congrArg (fun P : Polynomial ℝ => P.eval (1/2) - P.eval (-1/2)) he
    simp only [primitive,eval_add,eval_mul,eval_C,eval_zero,eval_M,eval_V,eval_L] at hd
    linarith
  rw [P_column] at hp
  rw [Q_column] at hq
  have hm := (mul_eq_zero.mp (hv _ _ _ hp)).resolve_right hl
  have hn := (mul_eq_zero.mp (hv _ _ _ hq)).resolve_right hl
  have H := hx.1
  rw [hm,hn] at H
  norm_num at H

def onCenter (x : Chart) := x 7 = 0 ∧ x 8 = 0 ∧ (x 2 = 0 ∨ x 6 = 0 ∧ x.beta = 0)

theorem detect (x : Chart) (hx : x.valid) (ho : 7 ≤ analyticOrderAt (I x.data) 0) :
    onCenter x := by
  have ht := jet_zero_of_le ho
  have hb : x 8 = 0 := by
    have h := ht 2 (by decide)
    rw [(chart_first x).1] at h
    linarith
  have ha : x 7 = 0 := by
    have h := ht 3 (by decide)
    rw [(chart_first x).2,hb] at h
    linarith
  refine ⟨ha,hb,or_iff_not_imp_left.mpr (fun hl => ?_)⟩
  have hα : x 6 = 0 := by
    have h := ht 4 (by decide)
    rw [chart_four x hx.1 ha hb] at h
    by_contra hne
    exact (show 8*x 2*x 6/15 ≠ 0 by positivity) h
  refine ⟨hα,?_⟩
  by_contra hβ
  refine hβ (extreme_beta (K_to_extreme hx hα (PQ_nonzero x hx hl) ?_))
  intro j hj
  have hm := ht j (Icc_subset_Icc_left (by decide) hj)
  have he := K_spec x hx.1 hα ha hb j (le_trans (by decide : 2 ≤ 5) hj.1)
  rw [hm,Complex.ofReal_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_left
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr hl) (Complex.ofReal_ne_zero.mpr hβ))

theorem centers_iff (x : Chart) (hx : x.valid) : Center x.data (-1) ↔ onCenter x := by
  refine ⟨fun hc => detect x hx (by rw [germ_center.mp hc]; exact le_top),
    fun h => chart_center x hx h.1 h.2.1 h.2.2⟩

theorem delta_nonneg (x : Chart) : 0 ≤ x.delta :=
  le_trans (abs_nonneg _) (le_trans (le_max_left _ _) (le_max_left _ _))

theorem delta_zero (x : Chart) (hx : x.valid) : x.delta = 0 ↔ onCenter x := by
  constructor
  · intro h
    obtain ⟨⟨hb,ha⟩,hα,hβ⟩ := (show (|x 8| ≤ 0 ∧ |x 7| ≤ 0) ∧
        x 2 * |x 6| ≤ 0 ∧ x 2 * |x.beta| ≤ 0 by
      simpa only [Chart.delta,max_le_iff] using h.le)
    refine ⟨abs_nonpos_iff.mp ha,abs_nonpos_iff.mp hb,or_iff_not_imp_left.mpr fun hl => ?_⟩
    have hp := lt_of_le_of_ne hx.2 (Ne.symm hl)
    exact ⟨by_contra fun hn => (not_lt.mpr hα) (mul_pos hp (abs_pos.mpr hn)),
      by_contra fun hn => (not_lt.mpr hβ) (mul_pos hp (abs_pos.mpr hn))⟩
  rintro ⟨ha,hb,hl|⟨hα,hβ⟩⟩ <;> simp [Chart.delta, *]

theorem centers : Centers := by
  intro x hx
  have he := (centers_iff x hx).trans (delta_zero x hx).symm
  exact ⟨centers_iff x hx,he,fun hn =>
    lt_of_le_of_ne (delta_nonneg _) (Ne.symm (mt he.mpr hn))⟩

theorem order_I_six (p : Pair) (hd : DegreeLE p 3) (hn : ¬Center p (-1)) :
    analyticOrderAt (I p) 0 ≤ 6 := by
  obtain ⟨x,hx,rfl⟩ := (coverage p).mp hd
  by_contra! h
  exact hn ((centers_iff x hx).mpr (detect x hx
    ((ENat.add_one_le_iff (by decide : (6 : ENat) ≠ ⊤)).mpr h)))

end
end SmalePugh.Proof.Cub
end

module

public import SmalePugh.Proof.BinomialCut
import Mathlib.Tactic.Linarith

/-!
# Endpoint-vanishing cardinal functions sharpened at a single interior site
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Nodes
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Polynomial Kinetics

def cap (c : ℝ) : Polynomial ℝ := 1 - (X - C c)^2

@[simp] theorem cap_eval (c t : ℝ) : (cap c).eval t = 1 - (t-c)^2 := by simp [cap]

theorem cap_bound {c t : ℝ} (hc : c ∈ Ioo (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    (cap c).eval t ∈ Ioc (0:ℝ) 1 := by
  rw [cap_eval]
  have hl : 0 < 1-(t-c) := by linarith [hc.1,ht.2]
  have hr : 0 < 1+(t-c) := by linarith [hc.2,ht.1]
  exact ⟨by nlinarith [mul_pos hl hr],sub_le_self _ (sq_nonneg _)⟩

theorem cap_strict {c t : ℝ} (h : t ≠ c) : (cap c).eval t < 1 := by
  rw [cap_eval]
  exact sub_lt_self _ (sq_pos_of_ne_zero (sub_ne_zero.mpr h))

theorem moderate {c : ℝ} (hc : c ∈ Ioo (0:ℝ) 1) {P : Polynomial ℝ} (hp : P.eval c = 1) :
    ∃ n : ℕ, ∀ t ∈ Icc (0:ℝ) 1, P.eval t ^ 2 * (cap c).eval t ^ n < 2 := by
  have he : ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc (0:ℝ) 1,
      P.eval t ^ 2 * (cap c).eval t ^ n < 2 := by
    apply filter_uniform isCompact_Icc
    intro t ht
    have hh : ∃ k : ℕ, P.eval t ^ 2 * (cap c).eval t ^ k < 2 := by
      by_cases he : t = c
      · exact ⟨0,by simp [he,hp]⟩
      have hu := (tendsto_pow_atTop_nhds_zero_of_lt_one (cap_bound hc ht).1.le
        (cap_strict he)).const_mul (P.eval t ^ 2)
      rw [mul_zero] at hu
      exact (hu.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 2))).exists
    obtain ⟨k,hk⟩ := hh
    have hu : Continuous (fun y => P.eval y ^ 2 * (cap c).eval y ^ k) :=
      (P.continuous.pow 2).mul ((cap c).continuous.pow k)
    have hq : (0:ℝ) < (cap c).eval t := (cap_bound hc ht).1
    filter_upwards [tendsto_fst.eventually (eventually_ge_atTop k),
      tendsto_snd.eventually (hu.continuousAt.eventually (gt_mem_nhds hk)),
      tendsto_snd.eventually ((cap c).continuous.continuousAt.eventually
        (lt_mem_nhds hq))] with v hv ha hb
    have hb' : (cap c).eval v.2 ≤ 1 := by rw [cap_eval]; exact sub_le_self _ (sq_nonneg _)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hb.le hb' hv) (sq_nonneg _)) ha
  exact he.exists

def anchor (s : Sites) (i : Tag) :=
  C ((s.x i*(1-s.x i))⁻¹) * X * (1-X) * cardPoly s.x i

@[simp] theorem anchor_self (s : Sites) (i : Tag) : (anchor s i).eval (s.x i) = 1 := by
  simp only [anchor,eval_mul,eval_C,eval_X,eval_sub,eval_one,cardPoly_self s.inj,mul_one]
  rw [mul_assoc,inv_mul_cancel₀ (mul_pos (s.inside i).1 (sub_pos.mpr (s.inside i).2)).ne']

theorem anchor_other (s : Sites) {i j : Tag} (h : i ≠ j) :
    (anchor s i).eval (s.x j) = 0 := by
  simp [anchor,cardPoly_other s.x h.symm]

@[simp] theorem anchor_ends (s : Sites) (i : Tag) :
    (anchor s i).eval 0 = 0 ∧ (anchor s i).eval 1 = 0 := by simp [anchor]

theorem anchor_degree (s : Sites) (i : Tag) : (anchor s i).natDegree ≤ 6 := by
  have hh := cardPoly_degree s.x i
  simp only [Tag,Fintype.card_prod,Fintype.card_bool] at hh
  unfold anchor
  exact (natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_C_mul_le _ _)
    (one_sub_degree _)) hh).trans (by simp)

end
end SmalePugh.Proof.Nodes
end

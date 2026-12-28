module

public import SmalePugh.Proof.MomentWitness
public import SmalePugh.Proof.RadicalSign
public import SmalePugh.Proof.Isolation
public import SmalePugh.Proof.Counts
public import SmalePugh.Proof.RationalTime
import Mathlib.Tactic.Linarith

/-!
# Counting distinct isolated returns between consecutive signed shots
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Sample
open SmalePugh.Support
@[expose] public section

open Polynomial Moments


def radius (i : ℕ) := Real.sqrt (node i)

theorem rad_pos (i : ℕ) : 0 < radius i := Real.sqrt_pos.mpr (node_pos _)
theorem rad_increasing : StrictMono radius :=
  fun _ _ h => Real.sqrt_lt_sqrt (node_pos _).le (node_strict h)

def Shots (p : Pair) (a σ : ℝ) (v : ℤ) (s : ℕ) : Prop :=
  ∀ i ≤ s, σ*radius i ∈ domain p a ∧
    0 < signAt v i * (ret p a (σ*radius i) - σ*radius i)

variable {p : Pair} {a σ : ℝ} {v : ℤ} {s : ℕ}

theorem Shots.noncenter (h : Shots p a σ v s) : ¬ Center p a := by
  intro hc
  obtain ⟨hd,he⟩ := h 0 (by omega)
  have hu : σ*radius 0 ∈ closed p a := by rwa [center_iff_eq.mp hc]
  rw [hu.2,sub_self,mul_zero] at he
  exact lt_irrefl _ he

theorem Shots.crossing (h : Shots p a σ v s) (i : ℕ) (hi : i < s) :
    ∃ r ∈ Ioo (radius i) (radius (i+1)), σ*r ∈ closed p a := by
  obtain ⟨hd,hv⟩ := h i hi.le
  obtain ⟨he,hw⟩ := h (i+1) hi
  let I := Icc (radius i) (radius (i+1))
  have ht (r : ℝ) (hr : r ∈ I) : σ*r ∈ domain p a := by
    rcases le_total 0 σ with hσ|hσ
    · exact (interval_domain p a).out hd he
        ⟨mul_le_mul_of_nonneg_left hr.1 hσ,mul_le_mul_of_nonneg_left hr.2 hσ⟩
    exact (interval_domain p a).out he hd
      ⟨mul_le_mul_of_nonpos_left hr.2 hσ,mul_le_mul_of_nonpos_left hr.1 hσ⟩
  let f := fun r => signAt v i * (ret p a (σ*r)-σ*r)
  have hf : ContinuousOn f I := by
    have hc : ContinuousOn (ret p a) (domain p a : Set ℝ) :=
      fun _ h' => (analytic_ret h').continuousAt.continuousWithinAt
    have hm : ContinuousOn (fun r => σ*r) I := (continuous_const.mul continuous_id').continuousOn
    exact continuousOn_const.mul ((hc.comp hm (fun r hr => ht r hr)).sub hm)
  rw [signAt_succ,neg_mul,neg_pos] at hw
  obtain ⟨r,hr,hr'⟩ := intermediate_value_Ioo' (rad_increasing (Nat.lt_succ_self i)).le hf
    (show (0:ℝ) ∈ Ioo (f (radius (i+1))) (f (radius i)) from ⟨hw,hv⟩)
  exact ⟨r,hr,ht r (Ioo_subset_Icc_self hr),
    sub_eq_zero.mp ((mul_eq_zero.mp hr').resolve_left (left_ne_zero_of_mul hv.ne'))⟩

theorem Shots.lower (h : Shots p a σ v s) (hσ : σ^2 = 1) : (s:ℕ∞) ≤ signed p a σ := by
  have hn : σ ≠ 0 := by intro h; simp [h] at hσ
  have hh (i : Fin s) := h.crossing i.val i.isLt
  choose x hx hhx using hh
  have hm : StrictMono x := by
    intro i j hij
    exact (hx i).2.trans_le ((rad_increasing.monotone (show i.val+1 ≤ j.val from hij)).trans
      (hx j).1.le)
  refine (le_encard_iff_exists_fin_injective _ _).mpr ⟨fun i => σ*x i,?_,?_⟩
  · intro i
    refine ⟨by rw [noncenter_isolated h.noncenter]; exact hhx i,?_⟩
    rw [← mul_assoc,← sq,hσ,one_mul]
    exact (rad_pos _).trans (hx i).1
  exact fun i j he => hm.injective (mul_left_cancel₀ hn he)

end
end SmalePugh.Proof.Sample
end

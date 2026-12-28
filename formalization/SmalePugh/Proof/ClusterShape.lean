module

public import SmalePugh.Proof.LevelRank
public import SmalePugh.Proof.SiteInsertion
public import SmalePugh.Proof.ScaleBrackets
import Mathlib.Tactic.Linarith

/-!
# The common background with four high-order zeros and equal positive ends
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Scales
open SmalePugh.Support
@[expose] public section


open Polynomial Nodes Kinetics Gaps Support.Growth

abbrev Stop := Option Tag

def stop (s : Sites) : Stop → ℝ
  | none => 1
  | some i => s.x i

theorem stop_pos (s : Sites) (j : Stop) : 0 < stop s j := by
  cases j with
  | none => exact zero_lt_one
  | some i => exact (s.inside i).1

theorem stop_mem (s : Sites) (j : Stop) : stop s j ∈ unitSeg := by
  cases j with
  | none => exact right_mem_Icc.mpr zero_le_one
  | some i => exact Ioo_subset_Icc_self (s.inside i)

theorem stop_inj (s : Sites) : Function.Injective (stop s) := by
  rintro (_|i) (_|j) h
  · rfl
  · exact ((s.inside j).2.ne' h).elim
  · exact ((s.inside i).2.ne h).elim
  · exact congrArg some (s.inj h)

abbrev width (m : ℕ) := 8*m+1

structure Shape (m : ℕ) where
  s : Sites
  hm : 0 < m
  D : Polynomial ℝ
  degD : D.natDegree ≤ 1
  posD : ∀ t ∈ unitSeg, 0 < D.eval t
  ends : (baseShape s m * D).eval 0 = (baseShape s m * D).eval 1

namespace Shape
variable {m : ℕ} (b : Shape m)

def H := baseShape b.s m * b.D

theorem degree : b.H.natDegree ≤ width m := by
  refine natDegree_mul_le.trans (Nat.add_le_add ?_ b.degD)
  simp only [baseShape,natDegree_pow,Sites.vanish,rootsOn_degree,Finset.card_univ,Tag,
    Fintype.card_prod,Fintype.card_bool]
  omega

theorem positive {t : ℝ} (ht : t ∈ unitSeg) (hn : ∀ i, t ≠ b.s.x i) :
    0 < b.H.eval t := by
  rw [H,eval_mul]
  exact mul_pos (baseShape_pos m hn) (b.posD t ht)

theorem start : 0 < b.H.eval 0 :=
  b.positive (left_mem_Icc.mpr zero_le_one) (fun i => (b.s.inside i).1.ne)

theorem edge : b.H.eval 0 = b.H.eval 1 := b.ends

theorem vanish (i : Tag) : b.H.eval (b.s.x i) = 0 := by
  rw [H,eval_mul,baseShape,eval_pow,Sites.vanish,rootsOn_zero _ (Finset.mem_univ _),
    zero_pow (Nat.mul_pos (by decide) b.hm).ne',zero_mul]

theorem nonneg (t) (ht : t ∈ unitSeg) : 0 ≤ b.H.eval t := by
  by_cases he : ∃ i, t = b.s.x i
  · obtain ⟨i,rfl⟩ := he
    exact (b.vanish i).symm.le
  exact (b.positive ht (not_exists.mp he)).le

theorem H_ne : b.H ≠ 0 := by
  intro h
  simpa only [h,eval_zero,lt_self_iff_false] using b.start

theorem deriv_ne : b.H.derivative ≠ 0 := by
  intro h
  have h₀ := b.start
  have h₁ := b.vanish (true,true)
  rw [eq_C_of_derivative_eq_zero h,eval_C] at h₀ h₁
  exact h₀.ne' h₁

end Shape

def place (i : Tag) : ℝ := (if i.2 then 1 else 4) + (if i.1 then 0 else 1)

def sizeAtZero (u : ℝ) := if u ∈ Ioo (0:ℝ) (1/6) then u else 1/7

theorem sizeAtZero_mem (u : ℝ) : sizeAtZero u ∈ Ioo (0:ℝ) (1/6) := by
  unfold sizeAtZero; split
  · assumption
  norm_num

def cluster (u : ℝ) : Sites where
  cut := 3 * sizeAtZero u
  hc := by obtain ⟨ha,hb⟩ := sizeAtZero_mem u; constructor <;> linarith
  x i := place i * sizeAtZero u
  inj := by
    rintro ⟨a,b⟩ ⟨c,d⟩ he
    have h := mul_right_cancel₀ (sizeAtZero_mem u).1.ne' he
    cases a <;> cases b <;> cases c <;> cases d <;> first | rfl | norm_num [place] at h
  place := by
    obtain ⟨ha,hb⟩ := sizeAtZero_mem u
    have h₀ : 0 < 3*sizeAtZero u := by linarith
    have h₁ : 3*sizeAtZero u < 1 := by linarith
    rintro ⟨i,j⟩
    cases i <;> cases j <;>
      simp only [place,edge,ite_true,ite_false,Bool.false_eq_true,
        uIoo_of_lt h₀,uIoo_of_gt h₁,mem_Ioo] <;> constructor <;> linarith

def formed {m : ℕ} (hm : 0 < m) (s : Sites) : Shape m where
  s := s
  hm := hm
  D := C ((baseShape s m).eval 0)*X+C ((baseShape s m).eval 1)*(1-X)
  degD := (natDegree_add_le _ _).trans (max_le
    ((natDegree_C_mul_le _ _).trans natDegree_X.le) ((natDegree_C_mul_le _ _).trans degree_one.le))
  posD := by
    intro t ht
    obtain ⟨h₀,h₁⟩ := baseShape_ends s m
    simp only [eval_add,eval_mul,eval_sub,eval_X,eval_C,eval_one]
    rcases ht.1.eq_or_lt with he|he
    · simpa only [← he,mul_zero,zero_add,sub_zero,mul_one] using! h₁
    exact add_pos_of_pos_of_nonneg (mul_pos h₀ he) (mul_nonneg h₁.le (sub_nonneg.mpr ht.2))
  ends := by
    simp only [eval_mul,eval_C,eval_add,eval_sub,eval_X,eval_one,mul_zero,mul_one,sub_zero,
      sub_self,zero_add,add_zero]
    exact mul_comm _ _

end
end SmalePugh.Proof.Scales
end

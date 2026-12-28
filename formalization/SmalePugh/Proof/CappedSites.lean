module

public import SmalePugh.Proof.SiteSpike
import Mathlib.Tactic.Linarith

/-!
# Separating the two classes of sites by complementary polynomial weights
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Nodes
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Polynomial

structure Bumps (s : Sites) where
  U : Tag → Polynomial ℝ
  self : ∀ i, (U i).eval (s.x i) = 1
  other : ∀ i j, i ≠ j → (U i).eval (s.x j) = 0
  ends : ∀ i, (U i).eval 0 = 0 ∧ (U i).eval 1 = 0
  bound : ∀ i t, t ∈ Icc (0:ℝ) 1 → (U i).eval t ∈ Icc (0:ℝ) 1
  strict : ∀ i t, t ∈ Icc (0:ℝ) 1 → t ≠ s.x i → (U i).eval t < 1

theorem has_bumps (s : Sites) : Nonempty (Bumps s) := by
  choose n hn using fun i => moderate (s.inside i) (anchor_self s i)
  let T := fun i => anchor s i ^ 2 * cap (s.x i) ^ n i
  let U := fun i => T i * (2 - T i) * cap (s.x i)
  have h₁ (i) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      0 ≤ (U i).eval t ∧ (U i).eval t ≤ (cap (s.x i)).eval t := by
    have hc := cap_bound (s.inside i) ht
    have hT : (T i).eval t ∈ Ico (0:ℝ) 2 := by
      simp only [T,eval_mul,eval_pow]
      exact ⟨mul_nonneg (sq_nonneg _) (pow_nonneg hc.1.le _),hn i t ht⟩
    simp only [U,eval_mul,eval_sub,eval_ofNat]
    exact ⟨mul_nonneg (mul_nonneg hT.1 (sub_nonneg.mpr hT.2.le)) hc.1.le,
      mul_le_of_le_one_left hc.1.le (by nlinarith [sq_nonneg (1-(T i).eval t)])⟩
  refine ⟨⟨U,fun i => ?_,fun i j h => ?_,fun i => ?_,fun i t ht =>
    ⟨(h₁ i t ht).1,(h₁ i t ht).2.trans (cap_bound (s.inside i) ht).2⟩,
    fun i t ht he => (h₁ i t ht).2.trans_lt (cap_strict he)⟩⟩
  · norm_num [U,T]
  · simp [U,T,anchor_other s h]
  · simp [U,T,(anchor_ends s i).1,(anchor_ends s i).2]

variable {s : Sites} (f : Bumps s)

def Bumps.holes (i : Bool) : Polynomial ℝ :=
  (1-f.U (i,true)) * (1-f.U (i,false))

theorem Bumps.holes_bdd (i : Bool) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (f.holes i).eval t ∈ Icc (0:ℝ) 1 := by
  obtain ⟨hl,hu⟩ := f.bound (i,true) _ ht
  obtain ⟨hl',hu'⟩ := f.bound (i,false) _ ht
  simp only [holes,eval_mul,eval_sub,eval_one]
  exact ⟨mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hu'),
    (mul_le_of_le_one_right (sub_nonneg.mpr hu) (sub_le_self _ hl')).trans (sub_le_self _ hl)⟩

theorem Bumps.holes_pos (i : Bool) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (h : ∀ u, t ≠ s.x u) : 0 < (f.holes i).eval t := by
  rw [holes,eval_mul,eval_sub,eval_one,eval_sub,eval_one]
  exact mul_pos (sub_pos.mpr (f.strict _ _ ht (h _))) (sub_pos.mpr (f.strict _ _ ht (h _)))

def Bumps.separator := C (1/2) * (1 + f.holes true - f.holes false)

theorem Bumps.separated (i j : Bool) :
    f.separator.eval (s.x (i,j)) = if i then 0 else 1 := by
  cases i <;> cases j <;>
    norm_num [separator,holes,f.self,f.other]

theorem Bumps.separator_ends : f.separator.eval 0 = f.separator.eval 1 := by
  simp [separator,holes,fun i => (f.ends i).1,fun i => (f.ends i).2]

theorem Bumps.separator_bdd {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    f.separator.eval t ∈ Icc (0:ℝ) 1 := by
  have hu := f.holes_bdd true ht
  have hv := f.holes_bdd false ht
  rw [separator,eval_mul,eval_C,eval_sub,eval_add,eval_one]
  constructor <;> linarith [hu.1,hu.2,hv.1,hv.2]

theorem Bumps.separator_strict {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (h : ∀ u, t ≠ s.x u) : f.separator.eval t ∈ Ioo (0:ℝ) 1 := by
  have hu := f.holes_pos true ht h
  have hv := f.holes_pos false ht h
  rw [separator,eval_mul,eval_C,eval_sub,eval_add,eval_one]
  constructor <;> linarith [(f.holes_bdd true ht).2,(f.holes_bdd false ht).2]

end
end SmalePugh.Proof.Nodes
end

module

public import SmalePugh.Proof.ShotCrossings
import Mathlib.Tactic.Linarith

/-!
# Signed brackets and the strip and initial-amplitude conditions
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Generic
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


variable {p : Pair} {σ x r R z : ℝ}

theorem sign_cases (h : σ ∈ signs) : σ = 1 ∨ σ = -1 := by simpa [signs] using h

theorem sq_sign (h : σ ∈ signs) : σ * σ = 1 := by
  rcases sign_cases h with rfl | rfl <;> norm_num

theorem sign_abs (h : σ ∈ signs) : |σ| = 1 := by
  rcases sign_cases h with rfl | rfl <;> norm_num

theorem signed_abs (h : σ ∈ signs) (hx : 0 < σ*x) : |x| = σ*x := by
  rw [← abs_of_pos hx,abs_mul,sign_abs h,one_mul]

def ray (σ R : ℝ) := {x : ℝ | R < σ*x}

theorem ray_open (σ R : ℝ) : IsOpen (ray σ R) :=
  isOpen_lt continuous_const (continuous_const.mul continuous_id')

theorem ray_connected (σ R : ℝ) : OrdConnected (ray σ R) := by
  refine ordConnected_iff.mpr fun x hx y hy _ u hu => ?_
  rcases le_total 0 σ with h|h
  · exact lt_of_lt_of_le hx (mul_le_mul_of_nonneg_left hu.1 h)
  exact lt_of_lt_of_le hy (mul_le_mul_of_nonpos_left hu.2 h)

def outer (σ R : ℝ) : Strip :=
  ⟨ray σ R,univ,ray_open _ _,isOpen_univ,ray_connected _ _,ordConnected_univ⟩

def inner (σ r : ℝ) : Strip :=
  ⟨ray σ 0,Ioo (-r) r,ray_open _ _,isOpen_Ioo,ray_connected _ _,ordConnected_Ioo⟩

def lower (z : ℝ) : Strip :=
  ⟨Ioo 0 z,univ,isOpen_Ioo,isOpen_univ,ordConnected_Ioo,ordConnected_univ⟩

@[simp] theorem hits_outer (p : Pair) (σ : ℝ) : hits p (outer σ 0) = branch p σ := by
  ext x
  simp [hits,outer,ray,branch]

theorem hits_large (hσ : σ ∈ signs) (hR : 0 ≤ R) : hits p (outer σ R) = large p σ R := by
  ext x
  simp only [hits,outer,ray,mem_ofPred_eq,mem_univ,implies_true,and_true,large,branch]
  constructor
  · rintro ⟨hx,h⟩
    exact ⟨⟨hR.trans_lt hx,h⟩,by rwa [signed_abs hσ (hR.trans_lt hx)]⟩
  rintro ⟨⟨hx,h⟩,hl⟩
  exact ⟨by rwa [signed_abs hσ hx] at hl,h⟩

theorem hits_lower (hz : z ∈ closed p 0) : hits p (lower z) = below p z := by
  rw [← picked_below hz]
  ext x
  simp [hits,lower,picked]

theorem hits_inner (p : Pair) (σ r : ℝ) : hits p (inner σ r) = small p σ r := by
  ext x
  constructor
  · rintro ⟨hx,hc,ht⟩
    refine ⟨⟨hx,hc⟩,fun t h => ⟨?_,abs_lt.mpr (ht _ h)⟩⟩
    exact abs_pos.mpr (right_ne_zero_of_mul (solves_sign (path_solves hc.1.1)
      (hyperbolic_isolated hc).2 (Icc_subset_uIcc h)).ne')
  · rintro ⟨⟨hx,hc⟩,ht⟩
    exact ⟨hx,hc,fun t h => abs_lt.mp (ht _ h).2⟩

end
end SmalePugh.Proof.Generic
end

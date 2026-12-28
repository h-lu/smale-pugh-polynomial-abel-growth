module

public import SmalePugh.Proof.PowerLeaves
import Mathlib.Tactic.Linarith

/-!
# A common three-shift formula for the product of two encoded functions
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Fusion
open SmalePugh.Support.Growth
@[expose] public section


open Polynomial

def wordShift (i : ℝ) (f : ℝ → ℝ) (z : ℝ) := z^i*f z

variable {z ν : ℝ} {f g : ℝ → ℝ}

theorem shift_deriv (hz : 0 < z) (i : ℝ) (h : DifferentiableAt ℝ f z) :
    deriv (wordShift i f) z = i*z^(i-1)*f z + z^i * deriv f z :=
  ((Real.hasDerivAt_rpow_const (Or.inl hz.ne')).mul h.hasDerivAt).deriv

theorem lie_product (hz : 0 < z) (i j : ℝ)
    (h : DifferentiableAt ℝ f z) (k : DifferentiableAt ℝ g z) :
    lie (wordShift i f) (wordShift j g) z - lie (wordShift j f) (wordShift i g) z =
      2*(j-i)*z^(i+j-1)*f z*g z := by
  rw [lie,lie,shift_deriv hz j k,shift_deriv hz i h,shift_deriv hz i k,shift_deriv hz j h]
  simp only [wordShift,Real.rpow_sub hz,Real.rpow_one,Real.rpow_add hz]
  ring

theorem shifts (h : ν ∈ ({-1,0,1} : Set ℝ)) :
    ∃ i ∈ ({-1,0,1} : Set ℝ), ∃ j ∈ ({-1,0,1} : Set ℝ), i+j = ν ∧ i < j := by
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  rcases h with rfl|rfl|rfl
  · exact ⟨-1,by simp,0,by simp,by norm_num,by norm_num⟩
  · exact ⟨-1,by simp,1,by simp,by norm_num,by norm_num⟩
  · exact ⟨0,by simp,1,by simp,by norm_num,by norm_num⟩

def Triple (first : Bool) (β : ℝ) (P m L R₀ J : ℕ) (F : Polynomial ℚ) : Prop :=
  ∀ ν ∈ ({-1,0,1} : Set ℝ),
    Represents first J m (2*L*R₀) (encoded first β P R₀ F ν)

variable {first : Bool} {β : ℝ} {P m L R₀ J K : ℕ} {F G : Polynomial ℚ}

theorem Triple.mono (h : Triple first β P m L R₀ J F) (hk : J ≤ K) :
    Triple first β P m L R₀ K F :=
  fun _ hν => rep_larger (h _ hν) hk le_rfl

theorem Triple.shifted (h : Triple first β P m L R₀ J F) (hν : ν ∈ ({-1,0,1} : Set ℝ)) :
    Represents first J m (2*L*R₀) (wordShift (κ first*ν) (encoded first β P R₀ F 0)) :=
  rep_congr (h _ hν) fun _ hz => encoded_shift _ _ _ _ _ _ hz

theorem Triple.diff (h : Triple first β P m L R₀ J F) (hz : 0 < z) :
    DifferentiableAt ℝ (encoded first β P R₀ F 0) z :=
  (rep_analytic (h 0 (by simp)) z hz).differentiableAt

theorem Triple.mul (h : Triple first β P m L R₀ J F) (k : Triple first β P m L R₀ J G) :
    Triple first β P m L (2*R₀) (2^(2*L*R₀+3)*J) (F*G) := by
  intro ν hν
  obtain ⟨i,hi,j,hj,rfl,hij⟩ := shifts hν
  let s := 2*L*R₀
  let i' := κ first*i
  let j' := κ first*j
  have hd : 2*(j'-i') ≠ 0 :=
    (mul_pos (by norm_num) (sub_pos.mpr (mul_lt_mul_of_pos_left hij (kappa_pos first)))).ne'
  have ha := rep_lie (h.shifted hi) (k.shifted hj)
  have hb := rep_lie (h.shifted hj) (k.shifted hi)
  have hc := rep_scale (rep_sum ha (rep_neg hb)) (2*(j'-i'))⁻¹
  rw [show 2*L*(2*R₀)=s+s by unfold s; ring,
    show 2^(2*L*R₀+3)*J=2^(s+1)*(J+J) + 2^(s+1)*(J+J) by unfold s; ring]
  apply rep_congr hc
  intro z hz
  rw [Pi.add_apply,Pi.neg_apply,← sub_eq_add_neg,
    lie_product hz _ _ (h.diff hz) (k.diff hz)]
  change (2*(j'-i'))⁻¹ * (2*(j'-i')*z^(i'+j'-1)*_ * _) = _
  rw [← mul_assoc,← mul_assoc,← mul_assoc,inv_mul_cancel₀ hd,one_mul]
  simp only [encoded,evalQ,eval₂_mul,mul_zero,add_zero]
  rw [show 1+((2*R₀:ℕ):ℝ)*β + κ first*(i+j) =
      (i'+j'-1)+(1+R₀*β)+(1+R₀*β) by unfold i' j'; push_cast; ring,
    Real.rpow_add hz (i'+j'-1+(1+R₀*β)),Real.rpow_add hz (i'+j'-1)]
  ring

end
end SmalePugh.Proof.Fusion
end

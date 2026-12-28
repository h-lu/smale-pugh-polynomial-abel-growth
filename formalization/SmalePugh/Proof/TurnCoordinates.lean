module

public import SmalePugh.Proof.TurnExit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# An exponential coordinate for the short part beyond each cut
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Compress
open Support Support.Flow Support.Lens Support.Compression Support.Planar
@[expose] public section

namespace Turn

/-- The normalized distance from the endpoint is extended constantly on the
other side of the cut, where it will only be used to bracket a first hit. -/
def height (δ x : ℝ) := Real.exp (-max x 0/δ)
def position (o : Bool) (δ y : ℝ) := pole o-dir o*(δ^2*y)

variable {o : Bool} {δ y σ r x : ℝ}

theorem height_mem (hδ : Small δ) (x : ℝ) : height δ x ∈ Ioc (0:ℝ) 1 :=
  ⟨Real.exp_pos _,Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (le_max_right _ _)) hδ.1.le)⟩

theorem height_lt (hδ : Small δ) (hx : 0 < x) : height δ x < 1 :=
  Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos
    (neg_neg_of_pos (hx.trans_le (le_max_left _ _))) hδ.1)

@[simp] theorem height_zero (δ : ℝ) : height δ 0 = 1 := by simp [height]

@[fun_prop] theorem height_cont (δ : ℝ) : Continuous (height δ) := by
  unfold height; fun_prop

theorem height_lip (hδ : Small δ) : ∃ C, LipschitzWith C (height δ) := by
  have hc : LipschitzOnWith 1 Real.exp (Iic 0) := by
    apply (convex_Iic (0:ℝ)).lipschitzOnWith_of_nnNorm_deriv_le
      (fun x _ => Real.differentiableAt_exp)
    intro x hx
    rw [Real.deriv_exp]
    simpa [← NNReal.coe_le_coe,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] using
      (Real.exp_le_one_iff.mpr hx)
  have hl : LipschitzWith ‖δ⁻¹‖₊ (fun x : ℝ => -max x 0*δ⁻¹) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have he := ((LipschitzWith.id.max_const (0:ℝ)).neg).dist_le_mul x y
    rw [NNReal.coe_one,one_mul,dist_eq_norm] at he
    rw [dist_eq_norm,← sub_mul,norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left he (norm_nonneg _)
  refine ⟨‖δ⁻¹‖₊,?_⟩
  have hm : MapsTo (fun x : ℝ => -max x 0*δ⁻¹) univ (Iic 0) :=
    fun x _ => mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_max_right _ _))
      (inv_nonneg.mpr hδ.1.le)
  simpa only [height,div_eq_mul_inv,Function.comp_def,one_mul] using!
    (lipschitzOnWith_univ.mp (hc.comp hl.lipschitzOnWith hm))

theorem position_mem (o : Bool) (hδ : Small δ) (hy : y ∈ Ioc (0:ℝ) 1) :
    position o δ y ∈ Ioo (0:ℝ) 1 := by
  have hp := mul_pos (pow_pos hδ.1 2) hy.1
  have hu : δ^2*y < 1 := (mul_le_of_le_one_right (sq_nonneg δ) hy.2).trans_lt
    (by nlinarith [hδ.1,hδ.2])
  cases o <;> norm_num [position,pole,dir] <;> constructor <;> linarith

theorem position_nonneg (o : Bool) (hδ : Small δ) (hy : y ∈ Icc (0:ℝ) 1) :
    0 ≤ position o δ y := by
  rcases hy.1.eq_or_lt with h|h
  · rw [← h]; cases o <;> norm_num [position,pole]
  exact (position_mem o hδ ⟨h,hy.2⟩).1.le

@[simp] theorem at_cut (o : Bool) (δ : ℝ) :
    position o δ 1 = if o then 1-δ^2 else δ^2 := by
  cases o <;> simp [position,pole,dir]

theorem past_cut (o : Bool) (hδ : Small δ) (hy : y < 1) :
    if o then 1-δ^2 < position o δ y else position o δ y < δ^2 := by
  have ht := mul_lt_of_lt_one_right (pow_pos hδ.1 2) hy
  cases o <;> norm_num [position,pole,dir] <;> linarith

theorem position_k (o : Bool) (δ y : ℝ) :
    k (position o δ y) = δ^2*y*(1-δ^2*y) := by
  cases o <;> norm_num [position,pole,dir,k]; ring

theorem position_dk (o : Bool) (δ y : ℝ) :
    dk (position o δ y) = -dir o*(1-2*(δ^2*y)) := by
  cases o <;> norm_num [position,pole,dir,dk]; ring

theorem position_deriv (o : Bool) (hδ : Small δ) {K : Set ℝ} {X : ℝ → ℝ} {s v : ℝ}
    (hd : HasDerivWithinAt X v K s) (hp : ∀ t ∈ K, 0 ≤ X t) (hs : s ∈ K) :
    HasDerivWithinAt (fun t => position o δ (height δ (X t)))
      (dir o*(δ*height δ (X s))*v) K s := by
  have hu : HasDerivWithinAt (fun t => max (X t) 0) v K s :=
    hd.congr (fun t ht => max_eq_left (hp t ht)) (max_eq_left (hp s hs))
  convert (((hu.neg.div_const δ).exp.const_mul (δ^2)).const_mul (dir o)).const_sub
    (pole o) using 1
  · rfl
  simp only [height,Pi.neg_apply]
  have hn := hδ.1.ne'
  field_simp

end Turn

namespace Design
open Turn

/-- After removing the singular factor at the cut, the denominator
extends continuously to δ = 0 even when the rescaled distance y vanishes. -/
def turnDen (D : Design) (o : Bool) (σ e δ r y : ℝ) :=
  let t := position o δ y
  let u := 1+σ*r
  ((1-2*(δ^2*y))/(1-δ^2*y)*D.C t u*D.V e t u +
    dir o*(δ*y)*e*D.Y e t u)/D.G t

def turnNum (D : Design) (o : Bool) (σ e δ r y : ℝ) :=
  dir o*σ*D.X e (position o δ y) (1+σ*r)

def turnRHS (D : Design) (o : Bool) (σ e δ r y : ℝ) :=
  D.turnNum o σ e δ r y / D.turnDen o σ e δ r y

variable (D : Design) {o : Bool} {σ e δ r y : ℝ}

theorem turnDen_eq (o : Bool) (σ e : ℝ) (hδ : Small δ) (r : ℝ) (hy : y ∈ Ioc (0:ℝ) 1) :
    D.turnDen o σ e δ r y =
      dir o*(δ*y)*D.U e δ (position o δ y) (1+σ*r) := by
  have hz := hδ.1
  have hu := hy.1
  have hn : 1-δ^2*y ≠ 0 := ne_of_gt (sub_pos.mpr
    ((mul_le_of_le_one_right (sq_nonneg δ) hy.2).trans_lt (by nlinarith [hδ.2])))
  simp only [turnDen,U,position_k,position_dk]
  rw [← mul_div_assoc]
  congr 1
  rw [mul_add,← mul_assoc _ e]
  congr 1
  rw [neg_mul,neg_div,neg_mul,neg_mul]
  have hj := sign_sq (dir_sign o)
  field_simp
  ring_nf
  simp [sq,hj]

end Design

end
end SmalePugh.Proof.Compress
end

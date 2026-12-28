module

public import SmalePugh.Proof.CompactBarrier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Propagating the residual bound from the regular singular point
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.PF
open SmalePugh.Support
@[expose] public section

open Bern


structure Controlled (E G : ℝ → Vec) : Prop where
  cont : ∀ i, ContinuousOn (fun z => E z i) (Ico 0 1)
  start : ∀ i, E 0 i = 0
  rate : ∀ x ∈ Ioo (0:ℝ) 1, ∀ i, HasDerivAt (fun z => E z i) (G x i) x
  equation : ∀ x ∈ Ioo (0:ℝ) 1, ∀ i,
    x * p x * G x i = dot (A x i) (E x) - res x i

variable {E G : ℝ → Vec} {x : ℝ}

theorem no_touch (h : Controlled E G) (hx : x ∈ Ioo (0:ℝ) 1) (i : Idx)
    {c u : ℝ} (hc : 0 < c) (hu : |u| = 1)
    (he : u*E x i = envelope c x)
    (hb : ∀ y ∈ Icc 0 x, ∀ j, |E y j| ≤ envelope c y) : False := by
  have hx' := Ioo_subset_Ico_self hx
  have hd := touch_slope hx.1 ((h.rate x hx i).const_mul u) (envelope_deriv c x) he
    (fun y hy => (le_abs_self _).trans (by rw [abs_mul,hu,one_mul]; exact hb y hy i))
  have hv : ∀ j, |u*E x j| ≤ envelope c x := by
    intro j; rw [abs_mul,hu,one_mul]; exact hb x (right_mem_Icc.mpr hx.1.le) j
  have hr := envelope_dot (v := fun j => u*E x j) hx' hc.le hv he
  rw [show dot (A x i) (fun j => u*E x j) = u*dot (A x i) (E x) from by unfold dot;ring] at hr
  have hp := p_lower hx'
  have hm := mul_le_mul_of_nonneg_left hd
    (mul_nonneg hx.1.le (show 0 ≤ p x by linarith))
  have heq := congrArg (u * ·) (h.equation x hx i)
  have hres : -(u*res x i) ≤ x^4/1000000 := (neg_le_abs _).trans
    (by rw [abs_mul,hu,one_mul]; exact (res_bound hx' i).1)
  have hx4 := pow_pos hx.1 4
  unfold tol at hm hr
  linarith [mul_le_mul_of_nonneg_right hp hx4.le]

theorem Controlled.close (h : Controlled E G) (hx : x ∈ Ico (0:ℝ) 1) (i : Idx) :
    |E x i| ≤ tol*x^4 := by
  by_contra! htop
  obtain ⟨y,hy,j,c,hc,he,hb⟩ := touch (E := E) hx.1
    (fun j => (h.cont j).mono (Icc_subset_Ico_right hx.2)) h.start htop
  have hy' : y ∈ Ioo (0:ℝ) 1 := ⟨hy.1,hy.2.trans_lt hx.2⟩
  rcases le_total 0 (E y j) with H|H
  · exact no_touch h hy' j hc (u := 1) (by norm_num) (by rwa [one_mul,← abs_of_nonneg H]) hb
  exact no_touch h hy' j hc (u := -1) (by norm_num)
    (by rwa [neg_one_mul,← abs_of_nonpos H]) hb

theorem Controlled.first (h : Controlled E G) (hx : x ∈ Ioo (0:ℝ) 1) (i : Idx) :
    |G x i| ≤ 2*tol*x^3 := by
  have hx' := Ioo_subset_Ico_self hx
  have hp := p_lower hx'
  apply (mul_le_mul_iff_right₀ (mul_pos hx.1 (show 0 < p x by linarith))).mp
  rw [← abs_of_pos (mul_pos hx.1 (show 0 < p x by linarith)),← abs_mul,h.equation x hx i,
    abs_of_pos (mul_pos hx.1 (show 0 < p x by linarith))]
  refine (abs_sub _ _).trans ((add_le_add (dot_bound (row_le hx' i) (h.close hx'))
    (res_bound hx' i).1).trans ?_)
  unfold tol
  linarith [mul_le_mul_of_nonneg_right hp (pow_nonneg hx.1.le 4),pow_nonneg hx.1.le 4]

end
end SmalePugh.Proof.PF
end

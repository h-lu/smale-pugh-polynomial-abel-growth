module

public import SmalePugh.Proof.CubeMesh
import Mathlib.Tactic.Linarith

/-!
# A zero theorem for continuous perturbations of the identity on a closed cube
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Cube
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Metric

variable {ι : Type} [Fintype ι] {N : ℕ} {p : Vec ι} {r : ℝ} {F : Vec ι → Vec ι}

def color (x : ℝ) : Bit := if 0 < x then 1 else 0

theorem color_ne {x y : ℝ} (h : color y ≠ color x) : ‖x‖ ≤ dist x y := by
  rw [Real.norm_eq_abs,Real.dist_eq]
  unfold color at h
  split at h <;> split at h
  · contradiction
  · rename_i hy hx
    rw [abs_of_nonpos (le_of_not_gt hx),abs_of_neg (by linarith : x-y < 0)]
    linarith
  · rename_i hy hx
    rw [abs_of_pos hx,abs_of_pos (by linarith : 0 < x-y)]
    linarith
  · contradiction

theorem boundary_data (hr : 0 < r) (hN : 0 < N)
    (he : ∀ x ∈ closedBall p r, ‖F x - (x-p)‖ < r) :
    BoundaryData N (fun i x => color (F (mesh p r N x) i)) := by
  intro i x
  have h := (pi_norm_lt_iff hr).mp (he _ (mesh_mem p x hr hN)) i
  simp only [Pi.sub_apply,Real.norm_eq_abs,abs_lt] at h
  constructor
  · intro hx
    rw [mesh_lo p r hx] at h
    exact ite_eq_right (by linarith)
  intro hx
  rw [mesh_hi p r hN hx] at h
  exact ite_eq_left (by linarith)

theorem near_zero (hr : 0 < r) (hf : ContinuousOn F (closedBall p r))
    (he : ∀ x ∈ closedBall p r, ‖F x - (x-p)‖ < r) (ε : ℝ) (hε : 0 < ε) :
    ∃ x ∈ closedBall p r, ‖F x‖ < ε := by
  classical
  have hu := (isCompact_closedBall _ _).uniformContinuousOn_of_continuous hf
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  obtain ⟨N,hN,hd⟩ := small_mesh hr hδ
  obtain ⟨x,hx⟩ := color_change (boundary_data hr hN he)
  refine ⟨_,mesh_mem p x hr hN,(pi_norm_lt_iff hε).mpr fun i => ?_⟩
  obtain ⟨y,hy,h'⟩ := hx i
  have ht := h _ (mesh_mem p x hr hN) _ (mesh_mem p y hr hN) ((mesh_near _ hr _ hy).trans_lt hd)
  exact (color_ne h').trans_lt ((dist_le_pi_dist _ _ i).trans_lt ht)

theorem zero (hr : 0 < r) (hf : ContinuousOn F (closedBall p r))
    (he : ∀ x ∈ closedBall p r, ‖F x - (x-p)‖ < r) :
    ∃ x ∈ closedBall p r, F x = 0 := by
  obtain ⟨x,hx,hm⟩ := (isCompact_closedBall _ _).exists_isMinOn
    (nonempty_closedBall.mpr hr.le) hf.norm
  refine ⟨x,hx,?_⟩
  by_contra hn
  obtain ⟨y,hy,hh⟩ := near_zero hr hf he _ (norm_pos_iff.mpr hn)
  exact hh.not_ge (hm hy)

end
end SmalePugh.Proof.Cube
end

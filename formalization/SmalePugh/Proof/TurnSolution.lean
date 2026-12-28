module

public import SmalePugh.Proof.TurnBand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Solving the turn and stopping at the first intersection
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Compress
open Support Support.Flow Support.Lens Support.Compression Support.Planar
@[expose] public section

namespace Design
open Turn
open scoped NNReal

def sweep (D : Design) (o : Bool) (σ e δ a s x : ℝ) :=
  D.turnRHS o σ e δ (run o a s) (Turn.height δ x)

def Tube (D : Design) (o : Bool) (σ e δ C a b : ℝ) :=
  ∀ r ∈ uIcc a b, ∀ y ∈ Icc (0:ℝ) 1, D.secure o σ e δ C r y

variable (D : Design) {o : Bool} {σ δ e C a b h z ε : ℝ}

set_option maxHeartbeats 500000 in
theorem sweep_solution (hη : 0 < D.η) (hδ : Small δ) (ht : 0 < length o a b)
    (hs : D.Tube o σ e δ C a b) :
    ∃ x, Follows (D.sweep o σ e δ a) 0 (length o a b) 0 x := by
  let T := length o a b
  let R := Icc 0 T ×ˢ Icc (0:ℝ) 1
  have hc : IsCompact R := isCompact_Icc.prod isCompact_Icc
  let F := fun s y => D.turnRHS o σ e δ (run o a s) y
  have hf : Scalar.RegularOn F R := by
    apply Scalar.regular_c1 hc
    rintro ⟨s,y⟩ ⟨ht,hy⟩
    have hz : 1-δ^2*y ≠ 0 := ne_of_gt (sub_pos.mpr
      ((mul_le_of_le_one_right (sq_nonneg δ) hy.2).trans_lt (by nlinarith [hδ.1,hδ.2])))
    have hg := (D.G_pos hη (position_nonneg o hδ hy)).ne'
    have hd := (hs _ (run_mem o ht) y hy).1
    exact (D.rhs_smooth o σ e hz hg hd).comp (s,y)
      (f := fun w : Plane => (δ,run o a w.1,w.2)) (by unfold run; fun_prop)
  obtain ⟨hF,L,hL⟩ := hf
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn hF
  obtain ⟨K,hK⟩ := height_lip hδ
  have hm (s) (ht : s ∈ Icc 0 T) (x : ℝ) : (s,Turn.height δ x) ∈ R :=
    ⟨ht,Ioc_subset_Icc_self (height_mem hδ x)⟩
  have hreg : Scalar.Regular (D.sweep o σ e δ a) 0 T (L*K) := by
    refine ⟨fun s ht => ?_,fun x => ?_, M.toNNReal,fun s ht x => ?_⟩
    · apply LipschitzWith.of_dist_le_mul
      intro x y
      rw [NNReal.coe_mul,mul_assoc]
      exact (hL s _ _ (hm s ht x) (hm s ht y)).trans
        (mul_le_mul_of_nonneg_left (hK.dist_le_mul _ _) L.coe_nonneg)
    · exact hF.comp (f := fun s => (s,Turn.height δ x)) (continuousOn_id.prodMk continuousOn_const) (fun s ht => hm s ht x)
    · exact (hM _ (hm s ht x)).trans (Real.le_coe_toNNReal M)
  exact hreg.solution ht.le _

structure Trip (o : Bool) (σ e δ a ε z t : ℝ) (x : ℝ → ℝ) : Prop where
  time : 0 < t
  path : Follows (D.sweep o σ e δ a) 0 t 0 x
  hit : x t = 0
  pos : ∀ s ∈ Ioo 0 t, 0 < x s
  radial : ∀ s ∈ Icc 0 t, run o a s ∈ Ioo (0:ℝ) 1
  den : ∀ s ∈ Icc 0 t, 0 < D.turnDen o σ e δ (run o a s) (Turn.height δ (x s))
  beginSpeed : 0 < D.sweep o σ e δ a 0 (x 0)
  endSpeed : D.sweep o σ e δ a t (x t) < 0
  output : run o a t ∈ window o
  close : |cubic (run o a t)/e-z| < ε

theorem trip_exists (hη : 0 < D.η) (hδ : Small δ)
    (hm : Mild (drift (tilt o σ D.τ) e) (C*e))
    (ht : Trials o (tilt o σ D.τ) C e ε h z)
    (hs : D.Tube o σ e δ C (start o e h) (far o e ε z)) :
    ∃ t x, D.Trip o σ e δ (start o e h) ε z t x := by
  let a := start o e h
  let s := length o a (near o e ε z)
  let T := length o a (far o e ε z)
  let L := drift (tilt o σ D.τ) e
  have hT : 0 < T := ht.first.trans ht.second
  obtain ⟨x,hx⟩ := D.sweep_solution hη hδ hT hs
  let y := fun u => D.sweep o σ e δ a u (x u)
  have hd (u) (hu : u ∈ Icc 0 T) := hs _ (run_mem o hu) _
    (Ioc_subset_Icc_self (height_mem hδ (x u)))
  have hb (u) (hu : u ∈ Icc 0 T) :
      run o a u ∈ Ioo (0:ℝ) 1 ∧ Squeezed o L (C*e) (run o a u) (y u) :=
    ⟨ht.radial hu,(hd u hu).2⟩
  have hw (u) (hu : u ∈ Icc s T) : run o a u ∈ window o :=
    window_span ht.early.1 ht.late.1 (run_tail o hu)
  obtain ⟨t,hu,he,hp⟩ := first_zero hm hx.1 ht.first ht.second (Scalar.on_segment hT.le hx).2 hb hw
    (by rw [run_length,← mul_assoc]; exact ht.lower)
    (by rw [run_length,← mul_assoc]; exact ht.upper)
  have hpos := ht.first.trans hu.1
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right hu.2.le
  have hbeg := left_mem_Icc.mpr hT.le
  have hend : t ∈ Icc 0 T := ⟨hpos.le,hu.2.le⟩
  have hmid := Ioo_subset_Icc_self hu
  refine ⟨t,x,hpos,⟨hx.1,?_⟩,he,hp,fun _ h => (hb _ (hsub h)).1,fun _ h => (hd _ (hsub h)).1,
    incoming hm (hb 0 hbeg).1 (by rw [run_zero]; exact ht.input.1) (hb 0 hbeg).2,
    outgoing hm (hb t hend).1 (hw t hmid) (hb t hend).2,hw t hmid,ht.close (run_tail o hmid)⟩
  rw [uIcc_of_le hpos.le]
  exact ⟨(Scalar.on_segment hT.le hx).1.mono hsub,fun u h =>
    ((Scalar.on_segment hT.le hx).2 u (hsub h)).mono hsub⟩

end Design

end
end SmalePugh.Proof.Compress
end

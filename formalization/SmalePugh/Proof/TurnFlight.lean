module

public import SmalePugh.Proof.TurnSolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Recovering the oriented flight in the polynomial field
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Compress
open Support Support.Flow Support.Lens Support.Compression Support.Planar
@[expose] public section

namespace Design
open Turn

def coordinate (o : Bool) (δ : ℝ) (x : ℝ → ℝ) (s : ℝ) :=
  position o δ (Turn.height δ (x s))
def gap (o : Bool) (σ a s : ℝ) := 1+σ*run o a s

variable (D : Design) {o : Bool} {σ e δ a ε z t s : ℝ} {x : ℝ → ℝ} {f g : BiPoly}

def turnPace (o : Bool) (σ e δ a : ℝ) (x : ℝ → ℝ) (s : ℝ) :=
  δ*Turn.height δ (x s) /
    (D.J (coordinate o δ x s)*D.turnDen o σ e δ (run o a s) (Turn.height δ (x s)))

def turnPath (o : Bool) (σ δ a : ℝ) (x : ℝ → ℝ) (s : ℝ) :=
  D.place (coordinate o δ x s) (gap o σ a s)

theorem coord_inside (hδ : Small δ) (o : Bool) (x : ℝ → ℝ) (s : ℝ) :
    coordinate o δ x s ∈ Ioo (0:ℝ) 1 := position_mem o hδ (height_mem hδ _)

theorem turnPace_pos (hη : 0 < D.η) (hδ : Small δ)
    (ht : D.Trip o σ e δ a ε z t x) (hs : s ∈ Icc 0 t) :
    0 < D.turnPace o σ e δ a x s :=
  div_pos (mul_pos hδ.1 (height_mem hδ _).1)
    (mul_pos (D.J_pos hη (coord_inside hδ o x s)) (ht.den s hs))

theorem turnPace_cont (hη : 0 < D.η) (hδ : Small δ)
    (ht : D.Trip o σ e δ a ε z t x) :
    ContinuousOn (D.turnPace o σ e δ a x) (Icc 0 t) := by
  have hy : ContinuousOn (fun s => Turn.height δ (x s)) (Icc 0 t) :=
    (height_cont δ).comp_continuousOn (Scalar.on_segment ht.time.le ht.path).1
  have hp : ContinuousOn (coordinate o δ x) (Icc 0 t) := by
    unfold coordinate position
    exact continuousOn_const.sub (continuousOn_const.mul (continuousOn_const.mul hy))
  have hd : ContinuousOn
      (fun s => D.turnDen o σ e δ (run o a s) (Turn.height δ (x s))) (Icc 0 t) := by
    intro s hs
    have hm := height_mem hδ (x s)
    have hn : 1-δ^2*Turn.height δ (x s) ≠ 0 := ne_of_gt (sub_pos.mpr
      ((mul_le_of_le_one_right (sq_nonneg δ) hm.2).trans_lt (by nlinarith [hδ.1,hδ.2])))
    have hg := (D.G_pos hη (coord_inside hδ o x s).1.le).ne'
    exact (D.den_smooth (r := run o a s) o σ e hn hg).continuousAt.comp_continuousWithinAt
      (f := fun u => (δ,run o a u,Turn.height δ (x u)))
      (continuousWithinAt_const.prodMk ((run_cont o a).continuousWithinAt.prodMk (hy s hs)))
  exact (continuousOn_const.mul hy).div ((D.J_cont.comp_continuousOn hp).mul hd)
    fun s hs => (mul_pos (D.J_pos hη (coord_inside hδ o x s)) (ht.den s hs)).ne'

theorem coordinate_rate (hη : 0 < D.η) (hδ : Small δ)
    (ht : D.Trip o σ e δ a ε z t x) (hs : s ∈ Icc 0 t) :
    HasDerivWithinAt (coordinate o δ x)
      (D.turnPace o σ e δ a x s*σ*D.J (coordinate o δ x s)*
      D.X e (coordinate o δ x s) (gap o σ a s)) (Icc 0 t) s := by
  have hn := (D.J_pos hη (coord_inside hδ o x s)).ne'
  have hp (u : ℝ) (hu : u ∈ Icc 0 t) : 0 ≤ x u := by
    rcases hu.1.eq_or_lt with he|he
    · rw [← he,ht.path.1]
    rcases hu.2.eq_or_lt with he'|he'
    · rw [he',ht.hit]
    exact (ht.pos u ⟨he,he'⟩).le
  convert position_deriv o hδ ((Scalar.on_segment ht.time.le ht.path).2 s hs) hp hs using 1
  · rfl
  simp only [turnPace,sweep,turnRHS,turnNum]
  unfold coordinate at hn
  unfold coordinate gap
  have hj := sign_sq (dir_sign o)
  field_simp
  ring_nf
  simp [sq,hj]

theorem gap_rate (hη : 0 < D.η) (hδ : Small δ)
    (ht : D.Trip o σ e δ a ε z t x) (hs : s ∈ Icc 0 t) :
    HasDerivWithinAt (gap o σ a)
      (D.turnPace o σ e δ a x s*σ*D.J (coordinate o δ x s)*
      D.U e δ (coordinate o δ x s) (gap o σ a s)) (Icc 0 t) s := by
  have hn := (D.J_pos hη (coord_inside hδ o x s)).ne'
  have hd := (ht.den s hs).ne'
  have he := D.turnDen_eq o σ e hδ (run o a s) (height_mem hδ (x s))
  change _ = dir o * (δ * Turn.height δ (x s)) *
    D.U e δ (coordinate o δ x s) (gap o σ a s) at he
  convert (((run_deriv o a s).const_mul σ).const_add 1).hasDerivWithinAt using 1
  · rfl
  unfold turnPace
  field_simp
  rw [he]
  have hj := sign_sq (dir_sign o)
  ring_nf
  simp [sq,hj]

theorem turn_velocity (hη : 0 < D.η) (hδ : Small δ)
    (hf : D.realizes e δ f g) (ht : D.Trip o σ e δ a ε z t x) (hs : s ∈ Icc 0 t) :
    HasDerivWithinAt (D.turnPath o σ δ a x)
      (D.turnPace o σ e δ a x s • σ • field f g (D.turnPath o σ δ a x s)) (Icc 0 t) s :=
  D.velocity (w := D.turnPace o σ e δ a x) hη hf (coord_inside hδ o x s)
    (D.coordinate_rate hη hδ ht hs) (D.gap_rate hη hδ ht hs)

end Design

end
end SmalePugh.Proof.Compress
end

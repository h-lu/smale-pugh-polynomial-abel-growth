module

public import SmalePugh.Proof.ScaleShots
import Mathlib.Tactic.Linarith

/-!
# The background primitive and the prescribed heights at marked times
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Scales
open SmalePugh.Support
@[expose] public section


open Polynomial Nodes Kinetics Gaps Support.Growth Real

namespace Construction
variable (d : Construction)


def ideal (i : Bool) (t : ℝ) := -sgn i * d.b.H.eval t ^ (d.k+3) / (d.k+3:ℝ)

def adjust (v : Control) (i : Bool) (c t : ℝ) :=
  Nodes.mass d.b.H (d.combined v i) t - Nodes.mass d.b.H (d.combined v i) c

def datum (i : Bool) : Stop → ℝ
  | none => 0
  | some u => if u.1 = i then 0 else 1/2

def aim (δ : ℝ) (i : Bool) (j : Stop) :=
  d.ideal i (stop d.b.s j) + d.θ δ ^ 4 * datum i j

def main (δ : ℝ) (v : Control) (i : Bool) := d.shot δ v i 0 0 (d.ideal i 0)

def residual (δ : ℝ) (v : Control) : Control := fun u =>
  (d.shot δ v u.1 0 (stop d.b.s u.2) (d.aim δ u.1 u.2) 0 - d.ideal u.1 0)/d.θ δ

@[fun_prop] theorem ideal_cont (i : Bool) : Continuous (d.ideal i) := by
  unfold ideal; fun_prop

theorem ideal_rate (i : Bool) : Derives (d.ideal i) (d.ground.rate i) unitSeg := by
  intro t _
  apply HasDerivAt.hasDerivWithinAt
  have ht := (((d.b.H.hasDerivAt t).pow (d.k+3)).const_mul (-sgn i)).div_const (d.k+3:ℝ)
  apply ht.congr_deriv
  simp only [Level.rate,ground,g,leading,eval_mul,eval_pow,Nat.cast_add,Nat.cast_ofNat,
    show d.k+3-1 = d.k+2 by omega,pow_add]
  field_simp

theorem ideal_ends (i : Bool) : d.ideal i 0 = d.ideal i 1 := by
  rw [ideal,ideal,d.b.edge]

theorem ideal_site (i : Bool) (u : Tag) : d.ideal i (d.b.s.x u) = 0 := by
  simp [ideal,d.b.vanish]

theorem adjust_rate (v : Control) (i : Bool) (c : ℝ) :
    Derives (d.adjust v i c) (d.ground.variation i v) unitSeg := by
  intro t _
  rw [Level.ground_change]
  exact ((mass_deriv d.b.H (d.combined v i) t).sub_const _).hasDerivWithinAt

theorem adjust_zero (v : Control) (i : Bool) (j : Stop) :
    d.adjust v i (stop d.b.s j) 0 = v (i,j) := by
  rw [adjust,d.means]
  simp [Nodes.mass]

theorem aim_none (δ : ℝ) (i : Bool) : d.aim δ i none = d.ideal i 0 := by
  simp only [aim,stop,datum,mul_zero,add_zero,d.ideal_ends]

theorem aim_active (δ : ℝ) (i j : Bool) : d.aim δ i (some (i,j)) = 0 := by
  simp [aim,stop,d.ideal_site,datum]

theorem aim_other (δ : ℝ) (i j : Bool) :
    2*d.h δ * d.aim δ i (some (!i,j)) = d.η δ ^ 2 := by
  simp only [aim,stop,d.ideal_site,datum,Bool.not_eq_self,ite_false,zero_add,d.η_eq,d.h_eq]
  ring

theorem aim_first (i : Bool) (j : Stop) :
    Tendsto (fun δ => (d.aim δ i j - d.ideal i (stop d.b.s j))/d.θ δ) pointFilter (𝓝 0) := by
  have hv := (d.θ_small.pow 3).mul_const (datum i j)
  rw [zero_pow (by decide : 3 ≠ 0),zero_mul] at hv
  refine hv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hp := d.θ_pos (show 0 < δ from hδ)
  rw [aim,add_sub_cancel_left]
  field_simp

end Construction

end
end SmalePugh.Proof.Scales
end

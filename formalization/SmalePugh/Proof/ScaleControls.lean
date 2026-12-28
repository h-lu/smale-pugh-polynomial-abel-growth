module

public import SmalePugh.Proof.SignedSamples
public import SmalePugh.Proof.CubeResidual
import Mathlib.Tactic.Linarith

/-!
# Separate linear controls for both branches on every interval
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Scales
open SmalePugh.Support
@[expose] public section


open Polynomial Nodes Kinetics Gaps Support.Growth Real

abbrev Control := Cube.Vec (Bool × Stop)

def common (v : Control) : Rows := fun j => -(v (true,j)+v (false,j))/2
def signed (v : Control) : Rows := fun j => (v (true,j)-v (false,j))/2

structure Construction where
  m : ℕ
  k : ℕ
  L : ℕ
  n : ℕ
  q : ℕ
  Z : ℝ
  hZ : 0 < Z
  b : Shape m
  sm : Samples b k L Z
  p : Data false n q
  length : q ≤ m

namespace Construction
variable (d : Construction)

def g := leading d.b.H d.k

def A (v : Control) := d.b.fill skew + d.b.lift (common v)
def B (v : Control) := d.sm.B + d.b.lift (signed v)
def combined (v : Control) (i : Bool) :=
  d.A v - C (sgn i) * (d.B v + d.g * d.sm.T)

theorem at_A (v : Control) (u : Tag) :
    (d.A v).eval (d.b.s.x u) = sgn u.1 * nodal u := by
  rw [A,eval_add,d.b.fill_at,d.b.lift_at,add_zero]; rfl

theorem at_B (v : Control) (u : Tag) : (d.B v).eval (d.b.s.x u) = nodal u := by
  rw [B,eval_add,d.sm.atSite,d.b.lift_at,add_zero]

theorem degree_A (v : Control) : (d.A v).natDegree ≤ width d.m+4 :=
  (natDegree_add_le _ _).trans (max_le (d.b.fill_degree _) (d.b.lift_deg _))

theorem degree_B (v : Control) : (d.B v).natDegree ≤ budget d.m d.k := by
  refine (natDegree_add_le _ _).trans (max_le d.sm.Bdeg ((d.b.lift_deg _).trans ?_))
  rw [budget,Nat.add_mul]
  omega

theorem mean_A (v : Control) : gaps d.b.s d.b.H (d.A v) = common v := by
  rw [A,map_add,d.b.fill_gaps,d.b.lift_gaps,zero_add]

theorem mean_B (v : Control) :
    gaps d.b.s d.b.H (d.B v+d.g*d.sm.T) = signed v := by
  rw [B,add_right_comm,map_add,d.b.lift_gaps,g,d.sm.balance,zero_add]

theorem means (v : Control) (i : Bool) (j : Stop) :
    Nodes.mass d.b.H (d.combined v i) (stop d.b.s j) = -v (i,j) := by
  change gaps d.b.s d.b.H (d.combined v i) j = _
  rw [combined,map_sub,C_mul',map_smul,d.mean_A,d.mean_B]
  cases i <;> simp [common,signed,sgn] <;> ring

theorem zero_A : Nodes.mass d.b.H (d.A 0) 1 = 0 := by
  have h := congrFun (d.mean_A 0) none
  change Nodes.mass d.b.H (d.A 0) 1 = _ at h
  simpa [common] using h

theorem zero_B : d.B 0 = d.sm.B := by
  rw [B,show signed 0 = 0 by ext; simp [signed],d.b.lift_zero,add_zero]

variable {α : Type} {l : Filter α} {v : α → Control} {w : Control}
    {x : α → ℝ} {t : ℝ}

theorem A_limit (hv : Tendsto v l (𝓝 w)) (hx : Tendsto x l (𝓝 t)) :
    Tendsto (fun a => (d.A (v a)).eval (x a)) l (𝓝 ((d.A w).eval t)) := by
  have hc : Continuous common := by unfold common; fun_prop
  simp only [A,eval_add]
  exact (((d.b.fill skew).continuous.tendsto _).comp hx).add
    (d.b.lift_limit ((hc.tendsto w).comp hv) hx)

theorem B_limit (hv : Tendsto v l (𝓝 w)) (hx : Tendsto x l (𝓝 t)) :
    Tendsto (fun a => (d.B (v a)).eval (x a)) l (𝓝 ((d.B w).eval t)) := by
  have hc : Continuous signed := by unfold signed; fun_prop
  simp only [B,eval_add]
  exact ((d.sm.B.continuous.tendsto _).comp hx).add
    (d.b.lift_limit ((hc.tendsto w).comp hv) hx)

end Construction

end
end SmalePugh.Proof.Scales
end

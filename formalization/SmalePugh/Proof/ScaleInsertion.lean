module

public import SmalePugh.Proof.ScaleControls
public import SmalePugh.Proof.OuterDecay
import Mathlib.Tactic.Linarith

/-!
# The three heights and insertion of the four active profiles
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


abbrev half := d.q/2
abbrev order := 3*d.half+1

def θ (δ : ℝ) := δ^d.half
def h (δ : ℝ) := δ^d.q
def η (δ : ℝ) := δ^(3*d.half)
def unitHeight (δ : ℝ) := δ^d.order
def τ (δ : ℝ) := δ^(d.order+1)

def Q (i : Tag) := localQ d.p motion i
def V (δ : ℝ) (i : Tag) := C (d.unitHeight δ) * zoomPoly (d.Q i) (d.b.s.x i) δ
def P (δ : ℝ) := insertAt d.b.s d.m d.b.D (d.V δ)

theorem qlarge : 4 ≤ d.q := d.p.length

theorem twice : d.q = 2*d.half := by
  obtain ⟨r,hr⟩ := d.p.even
  unfold half
  omega

theorem high : d.order < 2*d.m := by
  have := d.twice
  have := d.qlarge
  have := d.length
  unfold order
  omega

theorem half_large : 2 ≤ d.half := by unfold half; have := d.qlarge; omega

theorem order_gt : d.q < d.order := by
  have := d.twice
  unfold order
  omega

theorem h_eq (δ : ℝ) : d.h δ = d.θ δ ^ 2 := by
  unfold h θ
  rw [d.twice, mul_comm,pow_mul]

theorem η_eq (δ : ℝ) : d.η δ = d.h δ * d.θ δ := by
  rw [η,d.h_eq,θ,← pow_succ,← pow_mul,mul_comm]

theorem height_eq (δ : ℝ) : d.unitHeight δ = d.η δ * δ := pow_succ _ _
theorem τ_eq (δ : ℝ) : d.τ δ = d.unitHeight δ * δ := pow_succ _ _

theorem θ_pos {δ : ℝ} (hp : 0 < δ) : 0 < d.θ δ := pow_pos hp _
theorem h_pos {δ : ℝ} (hp : 0 < δ) : 0 < d.h δ := pow_pos hp _
theorem η_pos {δ : ℝ} (hp : 0 < δ) : 0 < d.η δ := pow_pos hp _
theorem unit_pos {δ : ℝ} (hp : 0 < δ) : 0 < d.unitHeight δ := pow_pos hp _
theorem τ_pos {δ : ℝ} (hp : 0 < δ) : 0 < d.τ δ := pow_pos hp _

theorem θ_small : Tendsto d.θ pointFilter (𝓝 0) :=
  small_power (show 0 < d.half by have := d.half_large; omega)

theorem η_small : Tendsto d.η pointFilter (𝓝 0) :=
  small_power (show 0 < 3*d.half by have := d.half_large; omega)

theorem h_small : Tendsto d.h pointFilter (𝓝 0) :=
  small_power (show 0 < d.q by have := d.qlarge; omega)

theorem unit_small : Tendsto d.unitHeight pointFilter (𝓝 0) := small_power (Nat.succ_pos _)
theorem τ_small : Tendsto d.τ pointFilter (𝓝 0) := small_power (Nat.succ_pos _)

theorem Qpos (i : Tag) (v : ℝ) : 0 < (d.Q i).eval v := localQ_pos d.p _ _ _
theorem Qdeg (i : Tag) : (d.Q i).natDegree = d.q := localQ_exact d.p across_motion _
theorem Qlead (i : Tag) : 0 < (d.Q i).leadingCoeff := localQ_lead d.p across_motion _

theorem P_ends (δ : ℝ) : (d.P δ).eval 0 = (d.P δ).eval 1 :=
  insertion_ends d.b.hm d.b.ends _

theorem V_eval (δ : ℝ) (i : Tag) (t : ℝ) :
    (d.V δ i).eval t = d.unitHeight δ * (d.Q i).eval (zoom (d.b.s.x i) δ t) := by
  rw [V,eval_mul,eval_C,eval_zoomPoly]

theorem P_site (δ : ℝ) (i : Tag) :
    (d.P δ).eval (d.b.s.x i) = d.unitHeight δ * (d.Q i).eval 0 := by
  rw [P,insertion_at _ d.b.hm,V_eval,zoom,sub_self,zero_div]

theorem P_degree (δ : ℝ) : (d.P δ).natDegree ≤ 25*d.m := by
  refine (insertion_degree d.b.s d.m (V := d.V δ) (k := d.q)
    (d.b.degD.trans (by have := d.qlarge; omega)) ?_).trans (by have := d.length; omega)
  intro i
  exact (natDegree_C_mul_le _ _).trans ((zoom_degree _ _ _).trans_eq (d.Qdeg _))

end Construction

end
end SmalePugh.Proof.Scales
end

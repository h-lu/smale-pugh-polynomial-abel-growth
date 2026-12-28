module

public import SmalePugh.Proof.ScaleProfile
import Mathlib.Tactic.Linarith

/-!
# One polynomial family for both amplitudes and both signs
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


def F (δ : ℝ) := d.P δ ^ 2 * (1+C (2*d.θ δ)*d.sm.T)
def forcing (δ : ℝ) (v : Control) := C (d.θ δ) * d.P δ * d.A v
def drag (δ : ℝ) (v : Control) := d.g + C (d.θ δ) * d.B v

def eqn (δ : ℝ) (v : Control) : Pair :=
  (C (-1/2)*(d.F δ).derivative - C (d.h δ)*d.forcing δ v,
    C (d.h δ)*d.drag δ v)

def drive (δ : ℝ) (v : Control) (i : Bool) (z : ℝ) : Drive :=
  ⟨C z + d.F δ,d.forcing δ v,C (-sgn i)*d.drag δ v⟩

def shot (δ : ℝ) (v : Control) (i : Bool) (z c r : ℝ) :=
  (d.drive δ v i z).Y δ (d.h δ) (d.τ δ) c r

theorem F_eval (δ t : ℝ) : (d.F δ).eval t =
    (d.P δ).eval t ^ 2 * (1+2*d.θ δ*d.sm.T.eval t) := by
  simp only [F,eval_mul,eval_pow,eval_add,eval_one,eval_C]

theorem F_zero (δ : ℝ) : (d.F δ).eval 0 = (d.P δ).eval 0 ^ 2 := by
  rw [F_eval,d.sm.ends.1,mul_zero,add_zero,mul_one]

theorem F_ends (δ : ℝ) : (d.F δ).eval 0 = (d.F δ).eval 1 := by
  rw [F_zero,F_eval,d.sm.ends.2,mul_zero,add_zero,mul_one,d.P_ends]

theorem drive_eval (δ : ℝ) (v : Control) (i : Bool) (z t : ℝ) :
    (d.drive δ v i z).F.eval t = z + (d.F δ).eval t := by
  rw [drive,eval_add,eval_C]

theorem force_eval (δ : ℝ) (v : Control) (t : ℝ) :
    (d.forcing δ v).eval t = d.θ δ*(d.P δ).eval t*(d.A v).eval t := by
  rw [forcing,eval_mul,eval_mul,eval_C]

theorem drag_eval (δ : ℝ) (v : Control) (t : ℝ) :
    (d.drag δ v).eval t = d.g.eval t + d.θ δ*(d.B v).eval t := by
  rw [drag,eval_add,eval_mul,eval_C]

theorem A_law (δ : ℝ) (v : Control) (i : Bool) (z t : ℝ) :
    -2*(d.eqn δ v).1.eval t = (d.drive δ v i z).F.derivative.eval t +
      2*d.h δ*(d.drive δ v i z).A.eval t := by
  simp only [eqn,drive,eval_sub,eval_mul,eval_C,map_add,derivative_C,zero_add]
  ring

theorem B_law (δ : ℝ) (v : Control) (i : Bool) (z t : ℝ) :
    -sgn i*(d.eqn δ v).2.eval t = d.h δ*(d.drive δ v i z).B.eval t := by
  simp only [eqn,drive,eval_mul,eval_C]; ring

abbrev deg := d.k * width d.m + 60*d.m

theorem F_degree (δ : ℝ) : (d.F δ).natDegree ≤ d.deg := by
  refine natDegree_mul_le.trans ?_
  rw [natDegree_pow]
  have ht := natDegree_add_le (1 : Polynomial ℝ) (C (2*d.θ δ)*d.sm.T)
  rw [natDegree_one,zero_max] at ht
  have hv := ht.trans ((natDegree_C_mul_le _ _).trans d.sm.Tdeg)
  have := d.P_degree δ
  have := d.b.hm
  unfold deg
  omega

theorem force_degree (δ : ℝ) (v : Control) : (d.forcing δ v).natDegree ≤ d.deg := by
  refine (natDegree_mul_le_of_le ((natDegree_C_mul_le _ _).trans (d.P_degree δ))
    (d.degree_A v)).trans ?_
  have := d.b.hm
  unfold deg width
  omega

theorem drag_degree (δ : ℝ) (v : Control) : (d.drag δ v).natDegree ≤ d.deg := by
  have hm : budget d.m d.k ≤ d.deg := by
    have := d.b.hm
    unfold budget deg width
    rw [Nat.add_mul]
    omega
  exact (natDegree_add_le _ _).trans (max_le
    ((lead_deg d.b.degree d.k).trans ((Nat.le_add_right _ 4).trans hm))
    ((natDegree_C_mul_le _ _).trans ((d.degree_B v).trans hm)))

theorem degree (δ : ℝ) (v : Control) : DegreeLE (d.eqn δ v) d.deg := by
  refine ⟨(natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans ?_)
    ((natDegree_C_mul_le _ _).trans (d.force_degree δ v))),
    (natDegree_C_mul_le _ _).trans (d.drag_degree δ v)⟩
  rw [natDegree_derivative]; exact (Nat.sub_le _ _).trans (d.F_degree δ)

theorem fixed {α : Type} {l : Filter α} {p : α → Control} {v : Control}
    (δ : ℝ) (i : Bool) (z : ℝ) (hp : Tendsto p l (𝓝 v)) :
    Drive.Varies l (fun a => d.drive δ (p a) i z) (d.drive δ v i z) := by
  constructor
  · simp only [drive]
    exact fun t => ((C z + d.F δ).continuous.tendsto t).comp tendsto_snd
  · intro t
    simp only [drive,force_eval]
    exact ((((d.P δ).continuous.tendsto t).comp tendsto_snd).const_mul _).mul
      (d.A_limit (hp.comp tendsto_fst) tendsto_snd)
  intro t
  simp only [drive,eval_mul,eval_C,drag_eval]
  exact (((d.g.continuous.tendsto t).comp tendsto_snd).add
    ((d.B_limit (hp.comp tendsto_fst) tendsto_snd).const_mul _)).const_mul _

end Construction

end
end SmalePugh.Proof.Scales
end

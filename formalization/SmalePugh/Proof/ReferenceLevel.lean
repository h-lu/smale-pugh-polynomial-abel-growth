module

public import SmalePugh.Proof.WeightedFloor
import Mathlib.Tactic.Linarith

/-!
# Factor the leading drift on the reference and on elevated trajectories
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Scales
open SmalePugh.Support
@[expose] public section


open Nodes Polynomial Real Gaps

structure Level (d : Construction) (z : ℝ) where
  R : ℝ → ℝ
  G : ℝ → ℝ
  cr : Continuous R
  cg : Continuous G
  nonneg : ∀ t ∈ unitSeg, ∀ᶠ x in 𝓝 t, 0 ≤ R x
  square : ∀ x, R x ^ 2 = z + d.b.H.eval x ^ 2
  factor : ∀ x, d.g.eval x = G x * R x
  zero : ∀ x, R x = 0 → d.b.H.eval x = 0

namespace Construction
variable (d : Construction)

def ground : Level d 0 where
  R := d.b.H.eval
  G t := d.b.H.derivative.eval t * d.b.H.eval t ^ d.k
  cr := d.b.H.continuous
  cg := by fun_prop
  nonneg t ht := by
    filter_upwards [(d.b.D.continuous.tendsto t).eventually
      (lt_mem_nhds (d.b.posD t ht))] with x hx
    rw [Shape.H,eval_mul,baseShape,eval_pow,pow_mul]
    exact mul_nonneg (pow_nonneg (sq_nonneg _) _) hx.le
  square _ := (zero_add _).symm
  factor t := by rw [g,leading,eval_mul,eval_pow,pow_succ,mul_assoc]
  zero _ h := h

def highLevel {z : ℝ} (hz : 0 < z) : Level d z where
  R := root d.b.H z
  G t := d.g.eval t / root d.b.H z t
  cr := root_cont _ _
  cg := d.g.continuous.div (root_cont _ _) (fun _ => (root_pos _ hz _).ne')
  nonneg _ _ := Eventually.of_forall fun _ => (root_pos _ hz _).le
  square _ := sq_sqrt (by positivity)
  factor t := (div_mul_cancel₀ _ (root_pos _ hz t).ne').symm
  zero _ h := ((root_pos _ hz _).ne' h).elim

end Construction

namespace Level
variable {d : Construction} {z : ℝ} (a : Level d z)

def rate (i : Bool) (t : ℝ) := -sgn i * d.g.eval t * a.R t

def variation (i : Bool) (v : Control) (t : ℝ) :=
  d.b.H.eval t*(d.A v).eval t - sgn i*((d.B v).eval t*a.R t +
    a.G t*(d.b.H.eval t ^ 2*d.sm.T.eval t))

theorem rate_cont (i : Bool) : Continuous (a.rate i) :=
  (continuous_const.mul d.g.continuous).mul a.cr

theorem var_cont (i : Bool) (v : Control) : Continuous (a.variation i v) := by
  unfold variation
  have := a.cr
  have := a.cg
  fun_prop

theorem ground_change (d : Construction) (i : Bool) (v : Control) (t : ℝ) :
    d.ground.variation i v t = d.b.H.eval t * (d.combined v i).eval t := by
  simp only [variation,Construction.ground,Construction.combined,Construction.g,leading,
    eval_sub,eval_mul,eval_C,eval_add,eval_pow,pow_succ]
  ring

theorem high_change (d : Construction) (hz : 0 < z) (i : Bool) (t : ℝ) :
    (d.highLevel hz).variation i 0 t = d.b.H.eval t * (d.A 0).eval t -
      sgn i * integrand d.b.H d.k d.sm.T d.sm.B z t := by
  simp only [variation,Construction.highLevel,d.zero_B,integrand,Construction.g]
  ring

end Level

end
end SmalePugh.Proof.Scales
end

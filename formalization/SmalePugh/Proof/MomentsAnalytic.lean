module

public import SmalePugh.Proof.SquareEquation
public import SmalePugh.Proof.FourJets
import Mathlib.Tactic.Linarith

/-!
# Real analyticity of all primitive moments
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Weight
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Cub Inverse Polynomial
open scoped ContDiff


def moment (x : Adapt) (j : ℕ) := m j (x 0) (x 1) (x 2)

theorem trace_primitive (q w h : ℝ) : asTrace (primitive q w h) =
    q • asTrace M + w • asTrace V + h • asTrace L := by
  ext t
  simp [primitive,asTrace,Arc.coeff_apply,smul_eq_mul]

theorem trace_moment (x : Adapt) (j : ℕ) :
    moment x j = Arc.J (asTrace L.derivative * (asTrace x.Q)^j) (Arc.final (-1) 1) := by
  symm
  apply Arc.J_eq (f := fun t => L.derivative.eval t * x.Q.eval t ^ j)
  intro t
  rw [ContinuousMap.mul_apply,ContinuousMap.pow_apply]
  rfl

theorem analytic_moment (x : Adapt) (j : ℕ) :
    AnalyticAt ℝ (fun y => moment y j) x := by
  have ht : AnalyticAt ℝ (fun y : Adapt => asTrace y.Q) x := by
    simp only [Adapt.Q,trace_primitive]
    apply ContDiffAt.analyticAt
    fun_prop
  simp only [trace_moment]
  exact ((ContinuousMap.evalCLM ℝ (M := ℝ) (Arc.final (-1) 1)).analyticAt _).comp
    ((Arc.J.analyticAt _).comp (analyticAt_const.mul (ht.pow _)))

theorem smooth_moment (j : ℕ) : ContDiff ℝ ω (fun x => moment x j) :=
  contDiff_iff_contDiffAt.mpr fun x => (analytic_moment x j).contDiffAt

end
end SmalePugh.Proof.Weight
end

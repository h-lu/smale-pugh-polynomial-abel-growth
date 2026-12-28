module

public import SmalePugh.Proof.PrimitiveBasis
import Mathlib.Tactic.Linarith

/-!
# The two cubic charts as maps in coefficient space
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Cub
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Polynomial

theorem P_column (x : Chart) : x.P =
    primitive (x 0*x 2) (x 0*x 3-x 1*x 6) (x 4-77/4*(x 1*x 6)) := by
  simp only [Chart.P,Chart.R,primitive,U_linear,map_mul,map_sub]
  ring

theorem Q_column (x : Chart) : x.Q =
    primitive (x 1*x 2) (x 1*x 3+x 0*x 6) (x 5+77/4*(x 0*x 6)) := by
  simp only [Chart.Q,Chart.R,primitive,U_linear,map_mul,map_add]
  ring

theorem PQ_ends (x : Chart) : Moments.ends (-1) x.P ∧ Moments.ends (-1) x.Q := by
  rw [P_column,Q_column]; exact ⟨primitive_ends ..,primitive_ends ..⟩

theorem chart_means (x : Chart) : mean x.data.1 = x 7 ∧ mean x.data.2 = x 8 :=
  ⟨prescribed_mean (PQ_ends x).2 _,prescribed_mean (PQ_ends x).1 _⟩

def columns (x : Chart) : Cubics :=
  (column (x 1*x 2) (x 1*x 3+x 0*x 6) (x 5+77/4*(x 0*x 6)) (x 7),
    column (x 0*x 2) (x 0*x 3-x 1*x 6) (x 4-77/4*(x 1*x 6)) (x 8))

theorem chart_data (x : Chart) : x.data = pair (columns x) := by
  simp only [Chart.data,fromPQ,P_column,Q_column,primitive_column,columns,pair]

theorem vec_data (x : Chart) : vec x.data = columns x := by rw [chart_data,vec_pair]

theorem chart_degree (x : Chart) : DegreeLE x.data 3 := by rw [chart_data]; exact degree_pair _

theorem adapt_P (x : Adapt) : x.P =
    primitive (x 3*x 0) (x 3*x 1+x 5) (x 3*x 2+x 4+77/4*x 5) := by
  simp only [Adapt.P,Adapt.Q,primitive,U_linear,map_mul,map_add]
  ring

def acols (x : Adapt) : Cubics :=
  (column (x 0) (x 1) (x 2) (x 6),
    column (x 3*x 0) (x 3*x 1+x 5) (x 3*x 2+x 4+77/4*x 5) (x 7))

theorem adapt_data (x : Adapt) : x.pair = pair (acols x) := by
  simp only [Adapt.pair,fromPQ,adapt_P,Adapt.Q,primitive_column,acols,pair]

theorem vec_adapt (x : Adapt) : vec x.pair = acols x := by rw [adapt_data,vec_pair]

theorem adapt_degree (x : Adapt) : DegreeLE x.pair 3 := by rw [adapt_data]; exact degree_pair _

theorem acols_origin : acols origin = base := by
  apply Prod.ext <;> funext i <;> fin_cases i <;>
    norm_num [acols,origin,extremePoint,column,base]

theorem origin_pair : origin.pair = pair base := by rw [adapt_data,acols_origin]

theorem base_formula : pair base = fromPQ 0 Qstar 0 0 := by
  rw [← origin_pair]
  simp [Adapt.pair,Adapt.P,Adapt.Q,primitive,origin,extremePoint,Qstar]

theorem W_formula : W = -4*Qstar := by
  apply Polynomial.funext
  intro t
  simp [W,Qstar,eval_U,eval_M,eval_V]
  ring

open scoped ContDiff
theorem smooth_columns : ContDiff ℝ ω columns := by
  unfold columns column
  apply ContDiff.prodMk <;> rw [contDiff_pi] <;> intro i <;> fin_cases i <;>
    simp <;> fun_prop

theorem smooth_acols : ContDiff ℝ ω acols := by
  unfold acols column
  apply ContDiff.prodMk <;> rw [contDiff_pi] <;> intro i <;> fin_cases i <;>
    simp <;> fun_prop

end
end SmalePugh.Proof.Cub
end

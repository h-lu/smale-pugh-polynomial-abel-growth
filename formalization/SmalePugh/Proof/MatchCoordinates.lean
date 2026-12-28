module

public import SmalePugh.Proof.MatchOrder
public import SmalePugh.Proof.FourDirections
public import SmalePugh.Proof.CriticalHeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# The four transverse parameters and the pair on the exceptional divisor
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Match
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open scoped unitInterval ContDiff
open Polynomial


open Cub Cubic.Kernels

abbrev Dir := ℝ × PF.Vec
abbrev Axis := Adapt × Dir
abbrev Point := Axis × ℝ

def lift (p : Point) : Adapt :=
  Weight.insert4 p.1.1 (p.2 * p.1.2.2 2) (p.2 * p.1.2.2 1)
    (p.2 * p.1.2.1) (p.2 * p.1.2.2 0)

def coords (p : Point) : Cubics := acols (lift p)
def pin (v : Dir) : Point := ((origin,v),0)
def line (v : Dir) (s : ℝ) : Cubics := coords ((origin,v),s)

theorem lift_smooth : ContDiff ℝ ω lift := by
  unfold lift Weight.insert4
  rw [contDiff_pi]
  intro i
  fin_cases i <;> simp <;> fun_prop

theorem coords_smooth : ContDiff ℝ ω coords := smooth_acols.comp lift_smooth

@[simp] theorem coords_pair (p : Point) : pair (coords p) = (lift p).pair :=
  (adapt_data _).symm

@[simp] theorem lift_pin (v : Dir) : lift (pin v) = origin := by
  funext i
  fin_cases i <;> simp [pin,lift,Weight.insert4,origin,extremePoint]

@[simp] theorem coords_pin (v : Dir) : coords (pin v) = base := by
  rw [coords,lift_pin,acols_origin]

@[simp] theorem line_zero (v : Dir) : line v 0 = base := coords_pin _

theorem coords_center (p : Axis) : Center (pair (coords (p,0))) (-1) := by
  rw [coords_pair]
  simp only [lift,zero_mul,Weight.pencil_eq]
  exact pencil_center _ _ (primitive_ends _ _ _)

theorem line_eq (v : Dir) (s : ℝ) : pair (line v s) =
    ((pair base).1+C (s*v.1), C s*numer v.2) := by
  rw [line,coords_pair]
  have he : (lift ((origin,v),s)).Q = Qstar := by
    simp [Adapt.Q,lift,Weight.insert4,origin,extremePoint,primitive,Qstar]
  rw [Adapt.pair,Adapt.P,he,base_formula]
  simp only [fromPQ,lift,Weight.insert4,origin,extremePoint,Matrix.cons_val,
    map_zero,zero_mul,zero_add,add_zero,numer,derivative_add,derivative_C_mul]
  congr 1
  simp only [map_mul]
  ring

theorem line_analytic (v : Dir) (s : ℝ) : AnalyticAt ℝ (line v) s :=
  coords_smooth.contDiffAt.analyticAt.comp (analyticAt_const.prod analyticAt_id)

theorem full_base {k y : ℝ} (hk : k^2 = 2) (hy : 0 < y) :
    k/y ∈ realDomain (pair base) := by
  refine ⟨model k y,model_solves hk (by rw [edge_W (Or.inl rfl),add_zero]) hy ?_⟩
  intro t ht
  rw [uIcc_of_le (by norm_num)] at ht
  exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hy) (PF.W_bounds ht).1

end
end SmalePugh.Proof.Match
end

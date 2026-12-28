module

public import SmalePugh.Proof.ChartCenters
import Mathlib.Tactic.Linarith

/-!
# Regular coordinates around either extreme branch
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Cub
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Polynomial

open scoped ContDiff

def adapted (v : Cubics) : Adapt :=
  let u := first v.2/first v.1
  let a := second v.2 - u*second v.1
  ![first v.1,second v.1,third v.1,u,third v.2-u*third v.1-77/4*a,a,average v.1,average v.2]

theorem acols_adapted (v : Cubics) (h : first v.1 ≠ 0) : acols (adapted v) = v := by
  apply Prod.ext
  · exact column_inv _
  · refine Eq.trans ?_ (column_inv v.2)
    change column _ _ _ _ = _
    simp [adapted,h]
    congr 1; ring

theorem adapted_acols (x : Adapt) (h : x 0 ≠ 0) : adapted (acols x) = x := by
  funext i
  fin_cases i <;> simp [adapted,acols,mul_div_cancel_right₀ _ h]; ring

theorem adapted_analytic {v : Cubics} (hv : first v.1 ≠ 0) : AnalyticAt ℝ adapted v := by
  apply ContDiffAt.analyticAt
  rw [contDiffAt_pi]
  intro i
  have h : v.1 2 ≠ 0 := by intro he; simp [first,he] at hv
  fin_cases i <;> simp [adapted,first,second,third,average] <;> fun_prop (disch := simp [h])

theorem adapt_inverse (x : Adapt) (hx : x 0 ≠ 0) :
    ∃ U ∈ 𝓝 (vec x.pair), ∃ F : Cubics → Adapt, AnalyticOnNhd ℝ F U ∧ F (vec x.pair) = x ∧
      ∀ y ∈ U, (F y).pair = pair y := by
  rw [vec_adapt]
  have he : first (acols x).1 ≠ 0 := by simpa [acols] using hx
  have hc : Continuous (fun v : Cubics => first v.1) := by unfold first; fun_prop
  refine ⟨{v | first v.1 ≠ 0},hc.continuousAt.eventually_ne he,
    adapted,fun y hy => adapted_analytic hy,adapted_acols x hx,fun y hy => ?_⟩
  rw [adapt_data,acols_adapted y hy]

theorem adapt_eq (x : Chart) (hx : x.valid) (hn : x 1 ≠ 0) : (adapt x).pair = x.data := by
  rw [adapt_data,chart_data]
  congr 1
  apply Prod.ext <;> change column _ _ _ _ = column _ _ _ _
  · simp [adapt]; congr 1; ring
  simp [adapt,Chart.beta]
  congr 1
  · field_simp
  · field_simp
    linear_combination x 6 * hx.1
  · field_simp
    linear_combination 77 * x 6 * hx.1

theorem adapted_origin : adapted base = origin := by
  rw [← acols_origin]
  exact adapted_acols origin (by simp [origin,extremePoint])

theorem near_origin : ∀ᶠ v in 𝓝 base, (adapted v).pair = pair v := by
  have he : first base.1 ≠ 0 := by norm_num [base,first]
  have hc : Continuous (fun v : Cubics => first v.1) := by unfold first; fun_prop
  filter_upwards [hc.continuousAt.eventually_ne he] with v hv
  rw [adapt_data,acols_adapted v hv]

end
end SmalePugh.Proof.Cub
end

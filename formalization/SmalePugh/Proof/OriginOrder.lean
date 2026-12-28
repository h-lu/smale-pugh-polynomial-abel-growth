module

public import SmalePugh.Proof.Centers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.ComputeDegree

/-!
# Sharpness of the undivided order eight at the trivial solution
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Cub
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Polynomial

theorem order_displacement_zero (p : Pair) :
    analyticOrderAt (displacement p (-1)) (0:ℝ) = 2 + analyticOrderAt (D p) 0 := by
  rw [displacement_order (zero_mem _ _),ite_eq_left rfl]
  rfl

theorem order_bound_zero (p : Pair) (hd : DegreeLE p 3) (hn : ¬Center p (-1)) :
    analyticOrderAt (displacement p (-1)) (0:ℝ) ≤ 8 ∧ analyticOrderAt (D p) 0 ≤ 6 := by
  rw [order_displacement_zero,← order_at_origin]
  have h := order_I_six p hd hn
  exact ⟨add_le_add_right h 2,h⟩

def exampleChart : Chart := frame 1 0 1 0 0 (-21/13)

theorem example_data : exampleChart.data = fromPQ M (C (-21/13)*L) 0 0 := by
  simp [exampleChart,frame_data,frameP,primitive]

theorem example_order :
    ¬Center exampleChart.data (-1) ∧ analyticOrderAt (D exampleChart.data) 0 = 6 := by
  let x := exampleChart
  have hx : x.valid := by norm_num [x,exampleChart,frame,Chart.valid]
  have hn : ¬Center x.data (-1) := by
    rw [centers_iff x hx]; norm_num [onCenter,Chart.beta,x,exampleChart,frame]
  refine ⟨hn,le_antisymm (order_bound_zero x.data (chart_degree _) hn).2 ?_⟩
  rw [← order_at_origin]
  apply (order_of_jet (j := 6)).mpr
  intro k hk
  change jet x.data (k+2) 1 = 0
  have ht := K_spec x hx.1 rfl rfl rfl
  have hh : x 5 = 21*x 0^2*d₀ x/13 := by norm_num [x,d₀,exampleChart,frame]
  interval_cases k
  · rw [(chart_first x).1]; norm_num [x,exampleChart,frame]
  · rw [(chart_first x).2]; norm_num [x,exampleChart,frame]
  · rw [chart_four x hx.1 rfl rfl]; norm_num [x,exampleChart,frame]
  · rw [← Complex.ofReal_eq_zero,ht 5 (by decide),K_five x hx.1]
    norm_num [x,exampleChart,frame]
  · rw [← Complex.ofReal_eq_zero,ht 6 (by decide),K_six x hx.1 rfl]
    norm_num [x,d₀,exampleChart,frame]
  · rw [← Complex.ofReal_eq_zero,ht 7 (by decide),K_seven x hx.1 rfl hh]
    norm_num [x,d₀,s₇,exampleChart,frame]

theorem example_degrees :
    (fromPQ M (C (-21/13)*L) 0 0).1.natDegree = 3 ∧
    (fromPQ M (C (-21/13)*L) 0 0).2.natDegree = 2 := by
  have hl : L.derivative = C (12/7)*X - C 4*X^3 := by
    apply Polynomial.funext; intro t; simp [deriv_L]
  have hm : M.derivative = 1-C 3*X^2 := by
    apply Polynomial.funext; intro t; simp [deriv_M]
  simp only [fromPQ,derivative_C_mul,hl,hm,map_zero,add_zero]
  constructor <;> compute_degree <;> norm_num

theorem originOrder : OriginOrder := by
  refine ⟨order_bound_zero,example_degrees.1,example_degrees.2,?_⟩
  rw [← example_data,order_displacement_zero,example_order.2]
  exact ⟨example_order.1,rfl⟩

end
end SmalePugh.Proof.Cub
end

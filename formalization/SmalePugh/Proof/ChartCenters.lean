module

public import SmalePugh.Proof.CompositeCenters
import Mathlib.Tactic.Linarith

/-!
# The two center strata and compact coverage of the cubic chart
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Cub
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Polynomial

def evenDiff (w h s : ℝ) : ℝ := (w * (-35 + 77*s) + h * (12/7-4*s))/2

theorem even_primitive (w h t : ℝ) :
    (primitive 0 w h).derivative.eval t = (2*t)*evenDiff w h (t^2) := by
  simp [primitive,evenDiff,deriv_V,deriv_L]
  ring

theorem odd_center (x : Chart) (hl : x 2 = 0) (ha : x 7 = 0) (hb : x 8 = 0) :
    Center x.data (-1) := by
  have hd (t : ℝ) : HasDerivAt (fun s => s^2) (2*t) t := by simpa using! (hasDerivAt_id' t).pow 2
  let A := evenDiff (x 1*x 3+x 0*x 6) (x 5+77/4*(x 0*x 6))
  let B := evenDiff (x 0*x 3-x 1*x 6) (x 4-77/4*(x 1*x 6))
  apply composite_center hd (A := A) (B := B) (by unfold A evenDiff; fun_prop)
    (by unfold B evenDiff; fun_prop) _ (by norm_num)
  intro t
  simp [Chart.data,fromPQ,P_column,Q_column,hl,ha,hb,even_primitive,A,B]

theorem slice_center (x : Chart) (l : ℝ) : Center (slice x l 0 0).data (-1) := by
  let R := primitive l (x 3) (x 0*x 4+x 1*x 5)
  have h : (slice x l 0 0).data = fromPQ (C (x 0)*R) (C (x 1)*R) 0 0 := by
    simp [Chart.data,Chart.P,Chart.Q,Chart.R,slice,R,primitive]
    congr 1 <;> ring
  rw [h]
  exact proportional (primitive_ends ..) _ _

theorem slice_recover (x : Chart) (hx : x 0^2+x 1^2 = 1) (ha : x 7 = 0) (hb : x 8 = 0) :
    slice x (x 2) (x 6) x.beta = x := by
  funext i
  fin_cases i <;> simp [slice,Chart.beta,ha,hb]
  · linear_combination x 4*hx
  · linear_combination x 5*hx

theorem chart_center (x : Chart) (hx : x.valid) (ha : x 7 = 0) (hb : x 8 = 0)
    (hc : x 2 = 0 ∨ x 6 = 0 ∧ x.beta = 0) : Center x.data (-1) := by
  rcases hc with hl | ⟨hα,hβ⟩
  · exact odd_center x hl ha hb
  have he := slice_recover x hx.1 ha hb
  rw [hα,hβ] at he
  exact he ▸ slice_center x (x 2)

theorem center_base : Center (pair base) (-1) := by
  have h := proportional (R := Qstar) (by norm_num [Moments.ends,Qstar,eval_M,eval_V]) 0 1
  simpa [base_formula] using h

theorem chartCoverage : ChartCoverage :=
  ⟨vec_pair,fun _ => ⟨pair_vec,fun h => h ▸ degree_pair _⟩,coverage,fun x =>
    ⟨(chart_means x).1,(chart_means x).2,PQ_ends x⟩,chart_bound,base_formula,W_formula,center_base⟩

theorem center_I {p : Pair} {ρ : ℝ} (hc : Center p (-1)) (hρ : 0 ≤ ρ)
    (hd : AnalyticOnNhd ℂ (I p) (disc ρ)) : EqOn (I p) 0 (disc ρ) :=
  hd.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (convex_closedBall _ _).isPreconnected (Metric.mem_closedBall_self hρ)
      (analyticOrderAt_eq_top.mp (germ_center.mp hc))

end
end SmalePugh.Proof.Cub
end

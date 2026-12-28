module

public import SmalePugh.Proof.ChartData
import Mathlib.Tactic.Linarith

/-!
# Polar coordinates for the two coefficients of the odd primitive
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Cub
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Polynomial

variable {x : Chart} {v : Cubics} {m n : ℝ}

def decode (v : Cubics) (m n : ℝ) : Chart :=
  let α := m*second v.1 - n*second v.2
  ![m,n,m*first v.2 + n*first v.1, m*second v.2 + n*second v.1,
    third v.2 + 77/4*(n*α),third v.1 - 77/4*(m*α),α,average v.1,average v.2]

theorem decode_columns (h : x 0^2+x 1^2 = 1) : decode (columns x) (x 0) (x 1) = x := by
  have h₁ : x 0 * (x 1*x 3 + x 0*x 6) - x 1 * (x 0*x 3 - x 1*x 6) = x 6 := by
    linear_combination x 6*h
  funext i
  fin_cases i <;> simp [decode,columns,h₁]
  · linear_combination x 2*h
  · linear_combination x 3*h

theorem columns_decode (h : m^2+n^2 = 1) (hs : n * first v.2 = m * first v.1) :
    columns (decode v m n) = v := by
  change (_,_) = (v.1,v.2)
  apply Prod.ext
  · refine Eq.trans ?_ (column_inv v.1)
    change column _ _ _ _ = _
    simp [decode]
    congr 1
    · linear_combination first v.1*h + m*hs
    · linear_combination second v.1*h
  · refine Eq.trans ?_ (column_inv v.2)
    change column _ _ _ _ = _
    simp [decode]
    congr 1
    · linear_combination first v.2*h - n*hs
    · linear_combination second v.2*h

theorem polar (a b : ℝ) : ∃ m n : ℝ, m^2+n^2 = 1 ∧ n*a = m*b ∧ 0 ≤ m*a+n*b := by
  by_cases hz : a^2+b^2 = 0
  · have ha : a = 0 := by nlinarith [sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a]
    exact ⟨1,0,by simp [ha,hb]⟩
  let d := Real.sqrt (a^2+b^2)
  have hd : 0 < d := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm hz))
  refine ⟨a/d,b/d,?_,by ring,?_⟩
  · rw [div_pow,div_pow,← add_div,show d^2 = a^2+b^2 by exact Real.sq_sqrt (by positivity)]
    exact div_self hz
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,← sq,← sq]
  positivity

theorem coverage (p : Pair) : DegreeLE p 3 ↔ ∃ x : Chart, x.valid ∧ x.data = p := by
  refine ⟨fun h => ?_,?_⟩
  · obtain ⟨m,n,h₁,h₂,h₃⟩ := polar (first (vec p).2) (first (vec p).1)
    exact ⟨decode (vec p) m n,⟨h₁,h₃⟩,by rw [chart_data,columns_decode h₁ h₂,pair_vec h]⟩
  rintro ⟨x,_,rfl⟩
  exact chart_degree x

theorem chart_bound (K : ℝ) : ∃ B : ℝ, ∀ x : Chart, x.valid → ‖vec x.data‖ ≤ K → ‖x‖ ≤ B := by
  let F := fun y : Cubics × ℝ × ℝ => decode y.1 y.2.1 y.2.2
  have hF : Continuous F := by
    rw [continuous_pi_iff]
    intro i
    fin_cases i <;> simp [F,decode,first,second,third,average] <;> fun_prop
  let S := Metric.closedBall (0:Cubics) K ×ˢ Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1
  have hS : IsCompact S := (isCompact_closedBall _ _).prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨B,hB⟩ := (hS.image hF.norm).bddAbove
  refine ⟨B,fun x hx hk => ?_⟩
  have hh := hx.1
  apply hB
  refine ⟨(vec x.data,x 0,x 1),⟨by simpa using hk, ⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩
  all_goals first | nlinarith [sq_nonneg (x 0),sq_nonneg (x 1)] | simp only [F,vec_data,decode_columns hh]

end
end SmalePugh.Proof.Cub
end

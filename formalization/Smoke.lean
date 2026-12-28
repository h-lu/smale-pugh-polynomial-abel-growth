module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Instances.ENat
public import Mathlib.Analysis.Complex.Basic

public section
namespace SmalePugh.Smoke

/-- Analytic order and geometric cardinality use the same extended naturals. -/
theorem origin : analyticOrderAt (𝕜 := ℂ) id 0 = ({0} : Set ℝ).encard :=
  analyticOrderAt_id.trans (Set.encard_singleton _).symm

#print axioms origin
#check ODE_solution_unique_of_mem_Icc_right
#check IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
#check MvPolynomial.totalDegree
#check analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero
#check Set.encard_lt_top_iff
#check ENat.nhds_natCast

end SmalePugh.Smoke

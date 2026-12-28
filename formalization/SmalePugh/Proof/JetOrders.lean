module

public import SmalePugh.Proof.JetTest
import Mathlib.Tactic.Linarith

/-!
# Translation between finite jets and exact analytic order
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Cub
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Polynomial

open Inverse
variable {f : ℂ → ℂ} {z : ℂ} {j : ℕ}

theorem tay_zero_iff : tay f z j = 0 ↔ iteratedDeriv j f z = 0 := by
  rw [tay,div_eq_zero_iff,or_iff_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))]

theorem order_iff (hf : AnalyticAt ℂ f z) :
    j ≤ analyticOrderAt f z ↔ ∀ k < j, tay f z k = 0 := by
  simp only [tay_zero_iff,natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf]

theorem order_eq_iff (hf : AnalyticAt ℂ f z) :
    analyticOrderAt f z = j ↔ (∀ k < j, tay f z k = 0) ∧ tay f z j ≠ 0 := by
  simp only [ne_eq,tay_zero_iff,analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hf]

theorem high_tay (hf : AnalyticAt ℂ f z) (h : j < analyticOrderAt f z) :
    tay f z j = 0 := by
  have h' : ((j+1:ℕ) : ENat) ≤ analyticOrderAt f z := by
    rw [Nat.cast_add,Nat.cast_one,ENat.add_one_le_iff (ENat.natCast_ne_top _)]
    exact h
  exact (order_iff hf).mp h' j (Nat.lt_succ_self _)

theorem order_of_jet {p : Pair} :
    j ≤ analyticOrderAt (I p) 0 ↔ ∀ k < j, jet p (k+2) 1 = 0 := by
  simp only [order_iff (analytic_I (backward_zero p 1)),tay_I,Complex.ofReal_eq_zero]

theorem jet_zero_of_le {p : Pair} (h : (7 : ENat) ≤ analyticOrderAt (I p) 0)
    (j : ℕ) (hj : j ∈ Icc (2:ℕ) 8) : jet p j 1 = 0 := by
  have h' := (order_of_jet (j := 7) (p := p)).mp h
  rcases hj with ⟨hl,hr⟩
  simpa only [Nat.sub_add_cancel hl] using h' (j-2) (by omega)

end
end SmalePugh.Proof.Cub
end

module

public import SmalePugh.Proof.MinorEstimates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# A sufficient differential system for the strict Wronskian estimates
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.PF
open SmalePugh.Support
@[expose] public section

open Bern


def origin : Vec := ![2,0,2/3]

theorem f_zero (i : Idx) : f 0 i = origin i := by
  have h (a : ℤ) (l : Co) : ev 64 (a::l) 0 = a := by
    simp [ev,arg,pol_cons]
  fin_cases i <;> norm_num [f,values,col,col0,col1,col2,origin,den,h]

structure Equation (S : ℝ → Vec) : Prop where
  cont : ∀ i, ContinuousOn (fun x => S x i) (Ico 0 1)
  start : ∀ i, S 0 i = origin i
  first : ∀ x ∈ Ioo (0:ℝ) 1, ∀ i, HasDerivAt (fun z => S z i) (slope S x i) x
  ode : ∀ x ∈ Ioo (0:ℝ) 1, ∀ i,
    x * p x * slope S x i = dot (A x i) (S x) + b x i

variable {S : ℝ → Vec}

theorem Equation.controlled (h : Equation S) :
    Controlled (fun x i => S x i - f x i) (fun x i => slope S x i - f₁ x i) := by
  refine ⟨fun i => (h.cont i).sub (fun _ hx =>
    (f_deriv hx.2 i).continuousAt.continuousWithinAt),fun i => ?_,
    fun x hx i => (h.first x hx i).sub (f_deriv hx.2 i),?_⟩
  · rw [h.start,f_zero,sub_self]
  intro x hx i
  rw [mul_sub,h.ode x hx i,res_eq hx.2]
  unfold dot
  ring

theorem Equation.second (h : Equation S) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (i : Idx) :
    HasDerivAt (fun z => slope S z i) (slope (slope S) x i) x ∧
    |slope (slope S) x i - f₂ x i| ≤ x^2/100000 := by
  let G := fun z i => slope S z i - f₁ z i
  have hh : HasDerivAt (fun z => slope S z i) (slope G x i + f₂ x i) x := by
    simpa only [Pi.add_def,sub_add_cancel] using
      (h.controlled.second_rate hx i).1.add (f₁_deriv hx.2 i)
  rw [show slope (slope S) x i = _ from hh.deriv,add_sub_cancel_right]
  exact ⟨hh,h.controlled.second hx i⟩

theorem Equation.minors (h : Equation S) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    1/20 ≤ cross (S x) (slope S x) ∧ x^2/10 ≤ det (S x) (slope S x) (slope (slope S) x) := by
  have h₂ := sq_nonneg x
  have h₃ := pow_le_pow_of_le_one hx.1.le hx.2.le (show 2 ≤ 3 by decide)
  have h₄ := pow_le_pow_of_le_one hx.1.le hx.2.le (show 2 ≤ 4 by decide)
  apply minor_signs hx _ _ (fun i => (h.second hx i).2)
  · intro i
    refine (h.controlled.close (Ioo_subset_Ico_self hx) i).trans ?_
    unfold tol; linarith
  intro i
  refine (h.controlled.first hx i).trans ?_
  unfold tol; linarith

end
end SmalePugh.Proof.PF
end

module

public import SmalePugh.Proof.ChartDivision
import Mathlib.Tactic.Linarith

/-!
# The first two inverse coefficients, with both means retained
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Cub
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Polynomial

open Inverse
variable {P Q : Polynomial ℝ}

theorem jetTwo (hP : Moments.ends (-1) P) (Q : Polynomial ℝ) (a b : ℝ) :
    jet (fromPQ P Q a b) 2 = fun t => -(P.eval t + (t+1)*b) := by
  apply realize_jet (j := 0)
  · simp [hP.1]
  intro t
  convert ((P.hasDerivAt t).add (((hasDerivAt_id' t).add_const 1).mul_const b)).neg using 1
  simp [force,fromPQ,jet]

theorem jetThree (hP : Moments.ends (-1) P) (hQ : Moments.ends (-1) Q) (a b : ℝ) :
    jet (fromPQ P Q a b) 3 =
      fun t => (P.eval t + (t+1)*b)^2 - (Q.eval t + (t+1)*a) := by
  apply realize_jet (j := 1)
  · simp [hP.1,hQ.1]
  intro t
  have dh (R : Polynomial ℝ) (c : ℝ) := (R.hasDerivAt t).add
    (((hasDerivAt_id' t).add_const 1).mul_const c)
  convert ((dh P b).pow 2).sub (dh Q a) using 1
  rw [force,show (1:ℕ)+1 = 2 from rfl,jetTwo hP Q]
  simp [fromPQ,jet]
  ring

theorem first_jets (hP : Moments.ends (-1) P) (hQ : Moments.ends (-1) Q) (a b : ℝ) :
    jet (fromPQ P Q a b) 2 1 = -2*b ∧ jet (fromPQ P Q a b) 3 1 = 4*b^2-2*a := by
  simp only [jetTwo hP Q,jetThree hP hQ,hP.2,hQ.2]
  constructor <;> ring

theorem chart_first (x : Chart) :
    jet x.data 2 1 = -2*x 8 ∧ jet x.data 3 1 = 4*x 8^2-2*x 7 :=
  first_jets (PQ_ends x).1 (PQ_ends x).2 _ _

def accum (F : ℝ → ℝ) (t : ℝ) := ∫ s in (-1:ℝ)..t, F s

@[simp] theorem accum_init (F : ℝ → ℝ) : accum F (-1) = 0 := intervalIntegral.integral_same

theorem d_accum {F : ℝ → ℝ} (hc : Continuous F) (t : ℝ) :
    HasDerivAt (accum F) (F t) t :=
  intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem continuous_accum {F : ℝ → ℝ} (hc : Continuous F) : Continuous (accum F) :=
  continuous_iff_continuousAt.mpr fun t => (d_accum hc t).continuousAt

theorem accum_eq {F H : ℝ → ℝ} (hc : Continuous F) (hd : ∀ t, HasDerivAt H (F t) t) (t : ℝ) :
    accum F t = H t - H (-1) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hc.intervalIntegrable _ _)

end
end SmalePugh.Proof.Cub
end

module

public import SmalePugh.Proof.FirstJets
import Mathlib.Tactic.Linarith

/-!
# Integrals for the zero-mean inverse transport coefficients
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Cub
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Polynomial

def S1 (P Q : Polynomial ℝ) (t : ℝ) :=
  accum (fun t => Q.derivative.eval t * P.eval t) t

theorem dS1 (P Q : Polynomial ℝ) (t : ℝ) :
    HasDerivAt (S1 P Q) (Q.derivative.eval t * P.eval t) t := by
  exact d_accum (F := fun t => Q.derivative.eval t * P.eval t) (by fun_prop) t

def S2 (P Q : Polynomial ℝ) (t : ℝ) :=
  accum (fun t => Q.derivative.eval t * P.eval t^2) t

theorem dS2 (P Q : Polynomial ℝ) (t : ℝ) :
    HasDerivAt (S2 P Q) (Q.derivative.eval t * P.eval t^2) t := by
  exact d_accum (F := fun t => Q.derivative.eval t * P.eval t^2) (by fun_prop) t

def S3 (P Q : Polynomial ℝ) (t : ℝ) :=
  accum (fun t => Q.derivative.eval t * (P.eval t^3 + P.eval t * Q.eval t)) t

theorem dS3 (P Q : Polynomial ℝ) (t : ℝ) :
    HasDerivAt (S3 P Q) (Q.derivative.eval t * (P.eval t^3 + P.eval t * Q.eval t)) t := by
  exact d_accum (F := fun t => Q.derivative.eval t * (P.eval t^3 + P.eval t * Q.eval t)) (by fun_prop) t

def S4 (P Q : Polynomial ℝ) (t : ℝ) :=
  accum (fun t => Q.derivative.eval t * (P.eval t^4 + 2*P.eval t^2 * Q.eval t)) t

theorem dS4 (P Q : Polynomial ℝ) (t : ℝ) :
    HasDerivAt (S4 P Q) (Q.derivative.eval t * (P.eval t^4 + 2*P.eval t^2 * Q.eval t)) t := by
  exact d_accum (F := fun t => Q.derivative.eval t * (P.eval t^4 + 2*P.eval t^2 * Q.eval t)) (by fun_prop) t

def S5 (P Q : Polynomial ℝ) (t : ℝ) :=
  accum (fun t => Q.derivative.eval t * (P.eval t^5 + 3*P.eval t^3 * Q.eval t +
    3/2*P.eval t * Q.eval t^2 + P.eval t^2 * S1 P Q t)) t

theorem dS5 (P Q : Polynomial ℝ) (t : ℝ) :
    HasDerivAt (S5 P Q) (Q.derivative.eval t * (P.eval t^5 + 3*P.eval t^3 * Q.eval t +
    3/2*P.eval t * Q.eval t^2 + P.eval t^2 * S1 P Q t)) t := by
  have h : Continuous (S1 P Q) := continuous_iff_continuousAt.mpr fun x => (dS1 P Q x).continuousAt
  exact d_accum (F := fun t => Q.derivative.eval t * (P.eval t^5 + 3*P.eval t^3 * Q.eval t +
    3/2*P.eval t * Q.eval t^2 + P.eval t^2 * S1 P Q t)) (by fun_prop) t

end
end SmalePugh.Proof.Cub
end

module

public import SmalePugh.Proof.KernelBasis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# First and second jets under a common scale and a change of variable
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.PF
open SmalePugh.Support
@[expose] public section

open Bern

open Cubic Cubic.Kernels Polynomial


theorem basis_rate {S : ℝ → Vec} {v : Vec} {x : ℝ}
    (h : ∀ i, HasDerivAt (fun y => S y i) (v i) x) (i : Idx) :
    HasDerivAt (fun y => basisMap (S y) i) (basisMap v i) x := by
  fin_cases i
  · exact h 0
  · exact (h 1).const_mul (-2)
  exact (((h 0).const_mul (4/11)).sub ((h 1).const_mul (8/77))).sub ((h 2).const_mul (12/11))

def u (y : ℝ) : ℝ := -y*scale y^3
def v (y : ℝ) : ℝ := -2*scale y^3
def w (y : ℝ) : ℝ := scale y * v y

theorem u_diff (y : ℝ) : DifferentiableAt ℝ u y :=
  (((hasDerivAt_id' y).neg).mul ((scale_deriv y).fun_pow 3)).differentiableAt
theorem v_diff (y : ℝ) : DifferentiableAt ℝ v y :=
  (((scale_deriv y).fun_pow 3).const_mul (-2)).differentiableAt
theorem w_diff (y : ℝ) : DifferentiableAt ℝ w y :=
  (scale_deriv _).differentiableAt.mul (v_diff y)

def T (y : ℝ) := basisMap (periods (coord y))
def T₁ (y : ℝ) := basisMap (slope periods (coord y))
def T₂ (y : ℝ) := basisMap (slope (slope periods) (coord y))

variable {y : ℝ}

theorem T_deriv (hy : 0 < y) (i : Idx) :
    HasDerivAt (fun z => T z i) (T₁ y i * v y) y :=
  (basis_rate (periods_equation.first _ (coord_mem hy)) i).comp y (coord_deriv y)

theorem T₁_deriv (hy : 0 < y) (i : Idx) :
    HasDerivAt (fun z => T₁ z i) (T₂ y i * v y) y :=
  (basis_rate (S := slope periods) (fun j => (periods_equation.second (coord_mem hy) j).1) i).comp
    y (coord_deriv y)

structure Regular (K : ℝ → Vec) : Prop where
  analytic : ∀ y ∈ Ici (0:ℝ), ∀ i, AnalyticAt ℝ (fun z => K z i) y
  eq : ∀ y > 0, ∀ i, K y i = raw (basis i) y

variable {K : ℝ → Vec}

theorem Regular.value (h : Regular K) (hy : 0 < y) (i : Idx) :
    K y i = scale y*T y i := (h.eq y hy i).trans (raw_basis hy i)

theorem Regular.first (h : Regular K) (hy : 0 < y) (i : Idx) :
    slope K y i = u y*T y i + w y*T₁ y i := by
  have hd := (scale_deriv y).mul (T_deriv hy i)
  have he : (fun z => K z i) =ᶠ[𝓝 y] _ :=
    (eventually_gt_nhds hy).mono (fun z hz => h.value hz i)
  have H := (hd.congr_of_eventuallyEq he).deriv
  rw [slope,H]; unfold u w; ring

theorem Regular.second (h : Regular K) (hy : 0 < y) (i : Idx) :
    slope (slope K) y i =
      deriv u y*T y i + (u y*v y+deriv w y)*T₁ y i + w y*v y*T₂ y i := by
  have hd := ((u_diff y).hasDerivAt.mul (T_deriv hy i)).add
    ((w_diff y).hasDerivAt.mul (T₁_deriv hy i))
  have he : (fun z => slope K z i) =ᶠ[𝓝 y] _ :=
    (eventually_gt_nhds hy).mono (fun z hz => h.first hz i)
  rw [slope,(hd.congr_of_eventuallyEq he).deriv]
  ring

end
end SmalePugh.Proof.PF
end

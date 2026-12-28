module

public import SmalePugh.Proof.LinearResponse
import Mathlib.Tactic.Linarith

/-!
# Primitives in the first variation equations
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Cub
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Polynomial

variable (Q : Polynomial ℝ)

def part (i : ℕ) (t : ℝ) := accum (fun v => L.derivative.eval v * Q.eval v^i) t

theorem dpart (i : ℕ) (t : ℝ) :
    HasDerivAt (part Q i) (L.derivative.eval t * Q.eval t^i) t :=
  d_accum (F := fun v => L.derivative.eval v * Q.eval v^i) (by fun_prop) t

@[simp] theorem start_part (i : ℕ) : part Q i (-1) = 0 := accum_init _

@[simp] theorem end_part_zero : part Q 0 1 = 0 := by
  simp only [part,accum,pow_zero,mul_one,integral_derivative,ml_end.1,ml_end.2,sub_zero]

theorem part_m (q w h : ℝ) (i : ℕ) : part (primitive q w h) i 1 = m i q w h := rfl

end
end SmalePugh.Proof.Cub
end

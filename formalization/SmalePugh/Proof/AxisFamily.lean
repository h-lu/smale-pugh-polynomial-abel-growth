module

public import SmalePugh.Proof.PartialPowers
import Mathlib.Tactic.Linarith

/-!
# The zero proportionality axis as a continuous family of quotients
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Cub
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Polynomial

def axisQ (n q w : ℝ) := C n * primitive q w 0

theorem axis_ends (n q w : ℝ) : Moments.ends (-1) (axisQ n q w) := by
  simp [axisQ,Moments.ends,(primitive_ends q w 0).1,(primitive_ends q w 0).2]

theorem axis_data (n q w g : ℝ) :
    (frame 0 n q w g 0).data = pencil (axisQ n q w) 0 g := by
  simp [frame_data,frameP,pencil,axisQ]

theorem K_axis_value (n q w : ℝ) (hn : n^2 = 1) (j : ℕ) (g : ℝ) :
    (-((q*n : ℝ) : ℂ)) * K (frame 0 n q w g 0) (j+2) =
      (response (axisQ n q w) 0 g (j+2) 1 : ℂ) := by
  refine extend_nonzero
    (f := fun t => (-((q*n : ℝ) : ℂ)) * K (frame 0 n q w t 0) (j+2))
    (g := fun t => (response (axisQ n q w) 0 t (j+2) 1 : ℂ))
    (continuous_const.mul ((K_continuous _).comp
      (frame_cont continuous_const continuous_const continuous_const continuous_const
        continuous_id continuous_const)))
    (Complex.continuous_ofReal.comp ((continuous_response (axisQ n q w) 0 (j+2)).comp
      (continuous_id.prodMk (continuous_const (y := (1:ℝ)))))) ?_ g
  intro t ht
  have he := K_spec (frame 0 n q w t 0) (by change (0:ℝ)^2+n^2 = 1; rw [hn]; norm_num) rfl rfl rfl (j+2) (by omega)
  rw [axis_data,response_endpoint _ _ (axis_ends ..)] at he
  change ((t * _ : ℝ) : ℂ) = (q:ℂ)*((0*0-n*t : ℝ) : ℂ)*K (frame 0 n q w t 0) (j+2) at he
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr ht)
  rw [← Complex.ofReal_mul,he]
  push_cast; ring

theorem axis_moment (n q w : ℝ) (i : ℕ) :
    part (axisQ n q w) i 1 = n^i * m i q w 0 := by
  rw [part,accum,m,intL,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [axisQ,eval_mul,eval_C,mul_pow]
  ring

end
end SmalePugh.Proof.Cub
end

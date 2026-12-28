module

public import SmalePugh.Proof.HigherCoefficients
import Mathlib.Tactic.Linarith

/-!
# The positive sextic and the last obstruction off the extreme axis
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Cub
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Polynomial

theorem obstruction_pos (l w : ℝ) (hn : (l,w) ≠ 0) : 0 < obstruction l w := by
  by_cases hw : w = 0
  · subst w
    have hl : l ≠ 0 := fun h => hn (by rw [h]; rfl)
    simp only [obstruction,zero_pow (by decide : 2 ≠ 0),zero_pow (by decide : 4 ≠ 0),
      zero_pow (by decide : 6 ≠ 0),mul_zero,add_zero,sub_zero]
    positivity
  rw [show obstruction l w =
    2919597*l^2*(l^2-25*w^2)^2 + 25381834*w^2*(l^2-26*w^2)^2 +
    30159460*l^2*w^4 + 5128063058*w^6 by unfold obstruction; ring]
  positivity

theorem K_six (x : Chart) (hx : x 0^2+x 1^2 = 1) (hg : x 4 = 0) :
    K x 6 = ((512*(21*x 0^2*d₀ x-13*x 5)/2207205 : ℝ) : ℂ) := by
  rw [K6_eval x hx hg,quotient3,d₀]
  congr 1; ring

def s₇ (x : Chart) := 4199*d₀ x*x 1+224*x 0^2*x 3*(95*x 2^2-3381*x 3^2)

theorem K_seven (x : Chart) (hx : x 0^2+x 1^2 = 1) (hg : x 4 = 0)
    (hh : x 5 = 21*x 0^2*d₀ x/13) :
    K x 7 = ((2048*x 0/1324007685 * s₇ x : ℝ) : ℂ) := by
  rw [K7_eval x hx hg,quotient4,hh,s₇,d₀]
  congr 1; ring

theorem d_ne (x : Chart) (hu : x 0 ≠ 0) (hs : s₇ x = 0) (hn : (x 2,x 3) ≠ 0) :
    d₀ x ≠ 0 := by
  intro hd
  have hw : x 3 ≠ 0 := by
    intro hw
    rw [d₀,hw] at hd
    exact hn (Prod.ext (show x 2 = 0 by nlinarith) hw)
  have he : s₇ x = 224*x 0^2*x 3*(1274*x 3^2) := by
    rw [s₇,hd]
    unfold d₀ at hd
    linear_combination (-224*x 0^2*x 3*95)*hd
  rw [he] at hs
  exact (show 224*x 0^2*x 3*(1274*x 3^2) ≠ 0 by positivity) hs

set_option maxHeartbeats 900000 in
theorem K_eight (x : Chart) (hx : x 0^2+x 1^2 = 1) (hg : x 4 = 0)
    (hh : x 5 = 21*x 0^2*d₀ x/13) (hu : x 0 ≠ 0) (hk : K x 7 = 0) (hn : (x 2,x 3) ≠ 0) :
    d₀ x ≠ 0 ∧ K x 8 = ((-32768*x 0^4*obstruction (x 2) (x 3) /
                (54800867226105*d₀ x) : ℝ) : ℂ) := by
  rw [K_seven x hx hg hh,Complex.ofReal_eq_zero] at hk
  have hs : s₇ x = 0 := (mul_eq_zero.mp hk).resolve_left (by positivity)
  have hd := d_ne x hu hs hn
  have en : x 1 = -224*x 0^2*x 3*(95*x 2^2-3381*x 3^2)/(4199*d₀ x) := by
    apply (eq_div_iff (by positivity)).mpr
    unfold s₇ at hs
    linear_combination hs
  refine ⟨hd,?_⟩
  rw [K8_eval x hx hg,quotient5,hh,en]
  apply congrArg Complex.ofReal
  field_simp
  unfold obstruction d₀
  ring

theorem K_eight_axis (x : Chart) (hx : x 0^2+x 1^2 = 1) (hg : x 4 = 0)
    (hu : x 0 = 0) (hh : x 5 = 0) :
    K x 8 = ((256*x 1^2*d₀ x/105105 : ℝ) : ℂ) := by
  rw [K8_eval x hx hg,quotient5,hu,hh,d₀]
  congr 1; ring

end
end SmalePugh.Proof.Cub
end

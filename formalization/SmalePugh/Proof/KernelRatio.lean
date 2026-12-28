module

public import SmalePugh.Support.Words
public import SmalePugh.Proof.RegularBand
import Mathlib.Tactic.Linarith

/-!
# Comparison of positive elementary paths with a common input at minus infinity
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Kinetics
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Real

variable {first : Bool} {z x y h : ℝ} {a : Letter}

def quotient (first : Bool) (z h : ℝ) := kernel first z h / z

theorem sqrt_gap (hz : 0 < z) : |h| < √(z+h^2) :=
  (lt_sqrt (abs_nonneg _)).mpr (by rw [sq_abs]; linarith)

theorem kernel_two (hz : 0 < z) (h : ℝ) :
    kernel false z h = z / (√(z+h^2)+h) := by
  have hu : 0 < √(z+h^2) + h := by linarith [(abs_lt.mp (sqrt_gap (h := h) hz)).1]
  rw [kernel,ite_eq_right (by decide),eq_div_iff hu.ne']
  nlinarith [sq_sqrt (show 0 ≤ z+h^2 by positivity)]

theorem kernel_pos (first : Bool) (hz : 0 < z) (hh : 0 ≤ h) :
    0 < kernel first z h := by
  cases first
  · rw [kernel_two hz]
    positivity
  simp only [kernel,ite_true]
  positivity

theorem quo_pos (first : Bool) (hz : 0 < z) (hh : 0 ≤ h) :
    0 < quotient first z h := div_pos (kernel_pos first hz hh) hz

theorem quo_anti (first : Bool) (hx : 0 < x) (hxy : x ≤ y) (hh : 0 ≤ h) :
    quotient first y h ≤ quotient first x h := by
  have hy := hx.trans_le hxy
  unfold quotient
  cases first
  · rw [kernel_two hx,kernel_two hy,div_right_comm,div_self hy.ne',div_right_comm x,div_self hx.ne']
    gcongr
  simp only [kernel,ite_true]
  gcongr

theorem log_gap (first : Bool) (hx : 0 < x) (hy : 0 < y) (hh : 0 ≤ h) :
    (log x-log y)*(quotient first x h-quotient first y h) ≤ 0 := by
  rcases le_total x y with he|he
  · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (log_le_log hx he))
      (sub_nonneg.mpr (quo_anti first hx he hh))
  exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (log_le_log hy he))
    (sub_nonpos.mpr (quo_anti first hy he hh))

theorem elementary_unique (ha : 0 < a.1) (hp : Profile a.2) (hz : 0 < z)
    (h₁ : Elementary first a z x) (h₂ : Elementary first a z y) : x = y := by
  obtain ⟨X,hX,hx,h⟩ := h₁
  obtain ⟨Y,hY,hy,k⟩ := h₂
  let f (v : ℝ) := log (X v) - log (Y v)
  let g (v : ℝ) := a.1 * (quotient first (X v) (a.2.eval v) - quotient first (Y v) (a.2.eval v))
  have hd (v : ℝ) : HasDerivAt f (g v) v := by
    have ht := ((h v).2.log (h v).1.ne').sub ((k v).2.log (k v).1.ne')
    convert ht using 1
    unfold g quotient
    ring
  have hm : Antitone (f^2) := by
    apply antitone_of_deriv_nonpos (fun v => ((hd v).pow 2).differentiableAt)
    intro v
    rw [((hd v).pow 2).deriv]
    norm_num
    have ht := mul_nonpos_of_nonneg_of_nonpos ha.le (log_gap first (h v).1 (k v).1 (hp.2.2 v))
    unfold f g
    linarith
  have ht : Tendsto (f^2) atBot (𝓝 0) := by
    simpa only [sub_self,zero_pow (by decide : 2 ≠ 0)] using!
      (((hX.log hz.ne').sub (hY.log hz.ne')).pow 2)
  have he : X = Y := by
    funext v
    apply log_injOn_pos (h v).1 (k v).1
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero (le_antisymm (hm.ge_of_tendsto ht v)
      (sq_nonneg (f v))))
  rw [he] at hx
  exact tendsto_nhds_unique hx hy

theorem step_eq (ha : 0 < a.1) (hp : Profile a.2) (hz : 0 < z)
    (h : Elementary first a z y) : step first a z = y := by
  have he : ∃ y, Elementary first a z y := ⟨_,h⟩
  rw [step,dite_eq_left he]
  exact elementary_unique ha hp hz he.choose_spec h

end
end SmalePugh.Proof.Kinetics
end

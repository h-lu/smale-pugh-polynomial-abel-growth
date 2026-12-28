module

public import SmalePugh.Proof.Oval
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The oriented speed on one turn of an oval

The angular equation is used only when the two square roots are positive.
The angular tangent multiplied by a strictly positive scalar is the
polynomial vector field at the same point.
-/

set_option autoImplicit false
noncomputable section
open Real Set
namespace SmalePugh.Proof.Oval
open Support Support.Planar Support.Flow
@[expose] public section

def radius (e h : ℝ) := √(1+e*h)
def X (e t h : ℝ) := -(radius e h) * cos t
def Z (e t h : ℝ) := radius e h * sin t
def A (η e t h : ℝ) := √(k η (X e t h))
def point (η e t h : ℝ) : Plane := (Z e t h * A η e t h, X e t h)
def angular (p : Pair) (δ η e t h : ℝ) : ℝ :=
  let x := X e t h
  let a := A η e t h
  (Z e t h*a+k η x)*a*forcing p δ x h
def speed (η e t h : ℝ) := 2*(1+e*h)*A η e t h^7

variable {p : Pair} {δ η e t h v : ℝ}

theorem radius_sq (hs : 0 < 1+e*h) : radius e h ^ 2 = 1+e*h := sq_sqrt hs.le

theorem XZ (t : ℝ) (hs : 0 < 1+e*h) : X e t h ^ 2 + Z e t h ^ 2 = 1+e*h := by
  rw [X,Z,mul_pow,mul_pow,neg_sq,← mul_add,cos_sq_add_sin_sq,mul_one,radius_sq hs]

theorem algebraic_speed {x z a S b : ℝ} (hs : S = 1+e*h) (hk : k η x = a^2)
    (ha : 0 < a) (he : e ≠ 0) (hz : x^2 + z^2 = S)
    (hb : 2*S*b = e*((z*a+k η x)*a*forcing p δ x h)) :
    vector p δ η e (z*a,x) = (2*S*a^7) •
      ((-x+b*z)*a-z*x*(z+b*x)/a,z+b*x) := by
  have hp : P η x (z*a) = k η x*S := by
    rw [P,hk,← hz]
    ring
  have hw : W p δ η e x (z*a) = 2*S*b*a^5 := by
    rw [W_eq he hs hp,hb,hk]
    ring
  have hg : G p δ η e x (z*a) = 2*S*a^5*(z+b*x) := by
    rw [G,hw,hp,hk]
    ring
  simp only [vector,Prod.smul_mk,smul_eq_mul,hg,hw,hp,hk]
  congr 1
  · field_simp
  · ring

theorem point_speed (he : e ≠ 0) (hs : 0 < 1+e*h) (hk : 0 < k η (X e t h))
    (hv : v = angular p δ η e t h) :
    let x := X e t h
    let z := Z e t h
    let a := A η e t h
    let b := e*v/(2*(1+e*h))
    vector p δ η e (point η e t h) = speed η e t h •
      ((-x+b*z)*a-z*x*(z+b*x)/a,z+b*x) := by
  apply algebraic_speed (S := 1+e*h) rfl (sq_sqrt hk.le).symm (sqrt_pos.mpr hk)
    he (XZ t hs)
  rw [mul_div_cancel₀ _ (by positivity),hv]
  rfl

theorem deriv_XZ {h : ℝ → ℝ} {I : Set ℝ} (hd : HasDerivWithinAt h v I t)
    (hs : 0 < 1+e*h t) :
    let b := e*v/(2*(1+e*h t))
    HasDerivWithinAt (fun u => X e u (h u)) (Z e t (h t)+b*X e t (h t)) I t ∧
    HasDerivWithinAt (fun u => Z e u (h u)) (-X e t (h t)+b*Z e t (h t)) I t := by
  have hr : HasDerivWithinAt (fun u => radius e (h u))
      (e*v/(2*(1+e*h t))*radius e (h t)) I t := by
    have he : e*v/(2*(1+e*h t))*radius e (h t) = e*v/(2*radius e (h t)) := by
      have hp : 0 < radius e (h t) := sqrt_pos.mpr hs
      rw [← radius_sq hs]
      field_simp
    rw [he]
    exact ((hd.const_mul e).const_add 1).sqrt hs.ne'
  constructor
  · convert hr.neg.mul (hasDerivAt_cos t).hasDerivWithinAt using 1 <;> try rfl
    rw [X,Z,Pi.neg_apply]
    ring
  · convert hr.mul (hasDerivAt_sin t).hasDerivWithinAt using 1 <;> try rfl
    rw [X,Z]
    ring

theorem deriv_point {h : ℝ → ℝ} {I : Set ℝ}
    (hd : HasDerivWithinAt h (angular p δ η e t (h t)) I t)
    (he : e ≠ 0) (hs : 0 < 1+e*h t) (hk : 0 < k η (X e t (h t))) :
    HasDerivWithinAt (fun u => point η e u (h u))
      ((speed η e t (h t))⁻¹ • vector p δ η e (point η e t (h t))) I t := by
  have ha : 0 < A η e t (h t) := sqrt_pos.mpr hk
  obtain ⟨hx,hz⟩ := deriv_XZ hd hs
  have hp : 0 < speed η e t (h t) := mul_pos (mul_pos two_pos hs) (pow_pos ha _)
  have hk' := (((hx.pow 2).const_sub (1+η)).sqrt hk.ne')
  rw [point_speed he hs hk rfl,inv_smul_smul₀ hp.ne']
  apply HasDerivWithinAt.prodMk _ hx
  convert hz.mul hk' using 1 <;> try rfl
  simp only [A,k,Pi.pow_apply,Nat.cast_ofNat, Nat.reduceSub,pow_one]
  ring

end
end SmalePugh.Proof.Oval
end

module

public import SmalePugh.Proof.PolynomialPlane

/-!
# A polynomial suspension for the uniformity corollary

Write the plane in the order (y,x), with x the coordinate along the
long axis. Set k = 1+η-x². In the region k > 0, the ellipses in
(x,y/√k) are labeled by h = (x²+y²/k-1)/e. We use the polynomial
(P-k)/e = k h to clear all denominators. The degree estimate in this
construction is used only for finiteness.
-/

set_option autoImplicit false
noncomputable section
namespace SmalePugh.Proof.Oval
open Support Support.Planar Support.Flow
@[expose] public section

def phi (x : ℝ) : ℝ := 1/2 + (3/4)*x - (1/4)*x^3
def k (η x : ℝ) : ℝ := 1 + η - x^2
def P (η x y : ℝ) : ℝ := k η x * x^2 + y^2
def offset (η e x y : ℝ) : ℝ := (P η x y - k η x) * e⁻¹
def forcing (p : Pair) (δ x h : ℝ) : ℝ :=
  (3/8)*(p.1.eval (phi x)*h^3 + p.2.eval (phi x)*h^2 + δ)
def W (p : Pair) (δ η e x y : ℝ) : ℝ :=
  e * (y+k η x) * ((3/8)*(p.1.eval (phi x)*offset η e x y^3 +
    p.2.eval (phi x)*offset η e x y^2*k η x + δ*k η x^3))
def G (p : Pair) (δ η e x y : ℝ) : ℝ :=
  2*P η x y*k η x*y + W p δ η e x y*x
def vector (p : Pair) (δ η e : ℝ) (z : Plane) : Plane :=
  (-2*P η z.2 z.1*k η z.2^3*z.2 + k η z.2*W p δ η e z.2 z.1*z.1 -
    z.2*z.1*G p δ η e z.2 z.1, k η z.2*G p δ η e z.2 z.1)

open Represented in
theorem polynomial {d : ℕ} {p : Pair} (hd : DegreeLE p d) (δ η e : ℝ) :
    ∃ f g, DegreeField f g (d*3+17) ∧ field f g = vector p δ η e := by
  have hx := second
  have hy := first
  have ht : Represented (fun z => phi z.2) 3 :=
    ((const _).add ((const _).mul hx)).sub ((const _).mul (hx.pow 3))
  have hk : Represented (fun z => k η z.2) 2 := (const _).sub (hx.pow 2)
  have hp : Represented (fun z => P η z.2 z.1) 4 := (hk.mul (hx.pow 2)).add (hy.pow 2)
  have ho : Represented (fun z => offset η e z.2 z.1) 4 := (hp.sub hk).mul (const _)
  have ha := (comp hd.1 ht).mul (ho.pow 3)
  have hb := ((comp hd.2 ht).mul (ho.pow 2)).mul hk
  have hc := (const δ).mul (hk.pow 3)
  have hw : Represented (fun z => W p δ η e z.2 z.1) (d*3+14) :=
    (((const e).mul (hy.add hk)).mul ((const (3/8)).mul ((ha.add hb).add hc))).mono (by omega)
  have hg : Represented (fun z => G p δ η e z.2 z.1) (d*3+15) :=
    (((((const 2).mul hp).mul hk).mul hy).add (hw.mul hx)).mono (by omega)
  have h := (((const (-2)).mul hp).mul (hk.pow 3)).mul hx
  obtain ⟨f,g,hfg,hv⟩ := Represented.pair
    (((h.add ((hk.mul hw).mul hy)).sub ((hx.mul hy).mul hg)).mono
      (show _ ≤ d*3+17 from by omega)) ((hk.mul hg).mono (by omega))
  exact ⟨f,g,hfg,funext hv⟩

/-- Substitution of the radial height, with the constant shift inside the
same polynomial scaling as both Abel coefficients. -/
theorem W_eq {p : Pair} {δ η e x y h S : ℝ} (he : e ≠ 0) (hs : S = 1+e*h)
    (hp : P η x y = k η x*S) :
    W p δ η e x y = e*(y+k η x)*k η x^3*forcing p δ x h := by
  have ho : offset η e x y = k η x*h := by
    rw [offset,hp,hs,show k η x*(1+e*h)-k η x = k η x*h*e by ring]
    exact mul_inv_cancel_right₀ he _
  rw [W,ho,forcing]
  ring

end
end SmalePugh.Proof.Oval
end

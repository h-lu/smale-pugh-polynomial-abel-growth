module

public import SmalePugh.Proof.LensPolynomial
public import SmalePugh.Proof.LensWeights
public import SmalePugh.Support.Compression
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Positive polynomial clearing on the compression strip

The high-degree polynomials Q and A occur linearly. In particular the
active equation is never divided by z minus the high-degree graph.
-/

set_option autoImplicit false
noncomputable section
open Set
namespace SmalePugh.Proof.Compress
open Support Support.Flow Support.Planar Support.Lens Support.Compression
@[expose] public section

theorem F_deriv (s : ℝ) : HasDerivAt F (-3*s^2 + 6*s - 2) s := by
  have h := hasDerivAt_id' s
  convert ((h.sub_const 1).mul h).mul (h.const_sub 2) using 1 <;> try rfl
  rw [Pi.mul_apply]
  ring

theorem linear_pos {η t : ℝ} (hη : 0 < η) (ht : 0 ≤ t) : 0 < 1+η*t :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg hη.le ht)

theorem graph_pos (m : ℕ) {η t : ℝ} (hη : 0 < η) (ht : 0 ≤ t) :
    0 < graph m η t := pow_pos (linear_pos hη ht) _

theorem chord_pos (m : ℕ) {η t : ℝ} (hη : 0 < η) (ht : 0 ≤ t) :
    0 < chord m η t :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg (sub_nonneg.mpr
    (one_le_pow₀ (le_add_of_nonneg_right (mul_nonneg hη.le zero_le_one)))) ht)

def clearedG (θ t z L : ℝ) := -3*z^2 + 6*z*L - 2*L^2 + θ*t*(z-L)
def clearedF (z L : ℝ) := (z-L)*z*(2*L-z)
def clearedW (μ z L V a : ℝ) := -μ*z*(2*L-z)*V - a

theorem scaledG {L : ℝ} (hL : L ≠ 0) (θ t z : ℝ) :
    L^2 * (deriv F (z/L) + θ*t*(z-L)/L^2) = clearedG θ t z L := by
  rw [(F_deriv _).deriv,clearedG]
  field_simp

theorem scaledF {L : ℝ} (hL : L ≠ 0) (z : ℝ) :
    L^3 * F (z/L) = clearedF z L := by
  rw [F,clearedF]
  field_simp

theorem scaledW {L : ℝ} (hL : L ≠ 0) (μ z V a : ℝ) :
    L^2 * (-μ * (z/L) * (2-z/L) * V - a/L^2) = clearedW μ z L V a := by
  rw [clearedW]
  field_simp

def Dtime (τ : ℝ) (m : ℕ) (η e : ℝ) (Q : BiPoly) (x : Plane) :=
  clearedG (τ*chord m η 1/Real.log (1/e)) x.1 x.2 (chord m η x.1) *
      ((x.2-graph m η x.1)/e) - val Q x.1 x.2

def polynomialField (μ τ : ℝ) (m : ℕ) (η e δ : ℝ) (Q A : BiPoly) (x : Plane) : Plane :=
  let t := x.1
  let z := x.2
  let T := 1+η*t
  let L := chord m η t
  let V := (z-graph m η t)/e
  let D := Dtime τ m η e Q x
  (k t*T*D, (m:ℝ)*η*z*k t*D - δ*dk t*T*clearedF z L*V +
    e*k t*T*clearedW μ z L V (val A t z))

theorem polynomial_eq (μ τ : ℝ) (m : ℕ) {η : ℝ} (e δ : ℝ) (Q A : BiPoly)
    (hη : 0 < η) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (z : ℝ) :
    polynomialField μ τ m η e δ Q A (t,z) =
      (k t * (1+η*t)) • slow μ τ m η e δ Q A (t,z) := by
  have hL := (chord_pos m hη ht.1.le).ne'
  have hT := (linear_pos hη ht.1.le).ne'
  have hk := (Lens.k_pos ht).ne'
  simp only [polynomialField,Dtime,slow,Prod.smul_mk,smul_eq_mul,scaledG hL]
  congr 1
  rw [← scaledF hL,← scaledW hL]
  generalize Real.log (1/e) = b
  generalize clearedG (τ * chord m η 1 / b) t z (chord m η t) *
    ((z-graph m η t)/e) - val Q t z = D
  generalize (z-graph m η t)/e = V
  generalize F (z/chord m η t) = s
  generalize -μ*(z/chord m η t)*(2-z/chord m η t)*V - val A t z / chord m η t^2 = w
  field_simp

theorem clearingDegree : ClearingDegree := by
  intro n m μ τ η e δ Q A hm _ hη _ _ hfit
  have ht := Represented.first
  have hz := Represented.second
  have hT : Represented (fun x => 1+η*x.1) 1 :=
    (Represented.const 1).add ((Represented.const η).mul ht)
  have hL : Represented (fun x => chord m η x.1) 1 :=
    (Represented.const 1).add ((Represented.const _).mul ht)
  have hV : Represented (fun x => (x.2 - graph m η x.1)/e) m :=
    ((hz.sub (hT.pow m)).mul (Represented.const e⁻¹)).mono (by omega)
  have hZ := ((Represented.const 2).mul hL).sub hz
  have hF : Represented (fun x => clearedF x.2 (chord m η x.1)) 3 :=
    ((hz.sub hL).mul hz).mul hZ
  have hG (θ : ℝ) :
      Represented (fun x => clearedG θ x.1 x.2 (chord m η x.1)) 2 :=
    ((((Represented.const (-3)).mul (hz.pow 2)).add
      (((Represented.const 6).mul hz).mul hL)).sub
      ((Represented.const 2).mul (hL.pow 2))).add
        (((Represented.const θ).mul ht).mul (hz.sub hL))
  have hd : Represented (Dtime τ m η e Q) (max (2+m) n) :=
    ((hG _).mul hV).sub (represented_val hfit.1.1)
  have hw := ((((Represented.const (-μ)).mul hz).mul hZ).mul hV).sub (represented_val hfit.1.2)
  have h₁ := (represented_k.mul hT).mul hd
  have h₂ := ((((Represented.const ((m:ℝ)*η)).mul hz).mul represented_k).mul hd).sub
    (((((Represented.const δ).mul represented_dk).mul hT).mul hF).mul hV)
  have h₃ := (((Represented.const e).mul represented_k).mul hT).mul hw
  obtain ⟨f,g,hfg,h⟩ := (h₁.mono (show _ ≤ max (m+5) (n+3) by omega)).pair
    ((h₂.add h₃).mono (by omega))
  have heq : field f g = polynomialField μ τ m η e δ Q A := funext h
  exact ⟨f,g,hfg,fun t ht z => heq ▸ polynomial_eq μ τ m e δ Q A hη ht z⟩

end
end SmalePugh.Proof.Compress
end

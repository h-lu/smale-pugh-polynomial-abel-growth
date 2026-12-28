module

public import SmalePugh.Proof.MeixnerSeries
import Mathlib.Tactic.Linarith

/-!
# Truncated orthogonality in the crossing polynomial
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Fusion
open SmalePugh.Support.Growth
@[expose] public section


open PowerSeries

def Z : PS →+* DS := C
def W : PS →+* DS := PowerSeries.map C
def T : DS := C (C t)
def diag : DS := geo (C t * X)
def rho : DS := Z ratio * W ratio

theorem transform {R : Type} [CommRing R] (a z w u v d : R)
    (hu : u * (1-a*z) = 1) (hv : v * (1-a*w) = 1) (hd : d*(1-a*z*w) = 1) :
    (1-a) * u^2 * ((1-a) * v^2) =
    d^2 * (1-a*((1-z)*u*((1-w)*v)))^2 := by
  have h : 1-a*((1-z)*u*((1-w)*v)) = u*v*((1-a)*(1-a*z*w)) := by
    calc
      _ = u*(1-a*z)*(v*(1-a*w)) - a*((1-z)*u*((1-w)*v)) := by rw [hu, hv, one_mul]
      _ = _ := by ring
  rw [h, ← mul_pow, show d * (u*v*((1-a)*(1-a*z*w))) =
      u*v*(1-a)*(d*(1-a*z*w)) by ring, hd]
  ring

theorem tensor_wave (k : ℕ) :
    Z (wave k) * W (wave k) =
      diag^2 * (1 - T*rho)^2 * rho^k := by
  have hu := congrArg Z (geo_inv t)
  have hv := congrArg W (geo_inv t)
  have ha : W (C t) = T := map_C C t
  have hb : Z (C t) = T := rfl
  simp only [map_mul, map_sub, map_one, ha, hb] at hu hv
  have hd : diag * (1 - T * Z X * W X) = 1 := by
    rw [show W X = X from map_X C]
    rw [← hb, ← map_mul]; exact geo_inv (C t * X)
  have h := transform _ _ _ _ _ _ hu hv hd
  have hr : 1 - T * rho =
      1 - T * ((1 - Z X) * Z (geo t) * ((1 - W X) * W (geo t))) := by
    simp only [rho, ratio, map_mul, map_sub, map_one]
  rw [hr, ← h, rho, wave, mul_pow]
  simp only [map_mul, map_pow, map_sub, map_one, ha, hb]
  ring

theorem tensor_sum (n : ℕ) :
    ∃ H : DS, diag^2 = (∑ k ∈ Finset.range n,
      C (C (((k+1 : ℕ) : RatPoly) * t^k)) * (Z (wave k) * W (wave k))) + C (C (t^n)) * H := by
  refine ⟨diag^2 * rho^n * (1+(n : DS)*(1-T*rho)), ?_⟩
  have h : (∑ k ∈ Finset.range n,
      C (C (((k+1 : ℕ) : RatPoly) * t^k)) * (Z (wave k) * W (wave k))) =
      diag^2 * ((1 - T*rho)^2 * ∑ k ∈ Finset.range n, ((k+1 : ℕ) : DS) * (T*rho)^k) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [tensor_wave, map_mul, map_mul, map_pow, map_pow, map_natCast, map_natCast, mul_pow]
    unfold T
    ring
  rw [h, finite_geo, map_pow, map_pow, mul_pow]
  unfold T
  ring

def entry (q r : ℕ) (p : DS) : RatPoly := coeff q (coeff r p)

theorem entry_tensor (q r : ℕ) (x : RatPoly) (a b : PS) :
    entry q r (C (C x) * (Z a * W b)) = x * (coeff q a * coeff r b) := by
  rw [entry, coeff_C_mul, coeff_C_mul, Z, W, coeff_C_mul, coeff_map, coeff_mul_C]

theorem entry_diag (q r : ℕ) :
    entry q r (diag^2) = if q = r then ((r+1 : ℕ) : RatPoly) * t^r else 0 := by
  rw [entry, diag, geo_sq, mul_pow, ← map_pow, coeff_natCast_mul, coeff_C_mul, coeff_X_pow]
  split <;> simp

theorem orthogonal (n q r : ℕ) :
    ∃ H : RatPoly,
    (if q = r then ((r+1 : ℕ) : RatPoly) * t^r else 0) =
    (∑ k ∈ Finset.range n, ((k+1 : ℕ) : RatPoly) * t^k * (e k q * e k r)) + t^n * H := by
  obtain ⟨H,h⟩ := tensor_sum n
  refine ⟨entry q r H, ?_⟩
  rw [← entry_diag, h]
  simp only [entry, map_add, map_sum, coeff_C_mul, e, Z, W, coeff_map, coeff_mul_C]

end
end SmalePugh.Proof.Fusion
end

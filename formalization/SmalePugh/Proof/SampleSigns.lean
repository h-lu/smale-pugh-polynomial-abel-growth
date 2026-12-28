module

public import SmalePugh.Proof.MomentSamples
import Mathlib.Tactic.Linarith

/-!
# An entirely integral criterion for alternating signs of the radical
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Sample
open SmalePugh.Support
@[expose] public section

open Polynomial Moments


def scale (L D : ℤ) : ℤ := L * 2^32 * D * (2^128 * D)^31

def samp (w P b : List ℤ) (D : ℤ) (i : ℕ) : ℤ :=
  isum (fun j c => c * imom w P b j * (2*(i:ℤ)+1)^j * (2^128*D)^(31-j)) 0 terms

def test (L : ℤ) (w P b : List ℤ) (D v : ℤ) (i : ℕ) : Bool :=
  decide (scale L D < v*(-1)^i*samp w P b D i*2^2900)

def signAt (v : ℤ) (i : ℕ) : ℝ := v*(-1:ℝ)^i

theorem signAt_succ (v : ℤ) (i : ℕ) : signAt v (i+1) = -signAt v i := by
  simp [signAt,pow_succ]

theorem abs_signAt {v : ℤ} (hv : |v| = 1) (i : ℕ) : |signAt v i| = 1 := by
  simp [signAt,abs_mul,abs_pow,← Int.cast_abs,hv]

variable {L D v : ℤ} {w P b : List ℤ} {i : ℕ}

theorem samp_eq (h : allBelow (iq L w) 208 = true)
    (hp : P.length ≤ 14) (hb : b.length ≤ 13) (hd : 0 < D) (i : ℕ) :
    (samp w P b D i:ℝ) = scale L D * trunc (pairAt P b D) (node i) := by
  rw [samp,isum_spec,trunc_eq,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range,terms_length] at hj
  have hj' : j ≤ 31 := by omega
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_add,Int.cast_ofNat,Int.cast_one,
    Int.cast_natCast,imom_spec h hp hb hj',pair_moment,node,scale]
  have he : ((2:ℝ)^128*D)^31 = (2^128*(D:ℝ))^(31-j) * (2^128*(D:ℝ))^j := by
    rw [← pow_add,Nat.sub_add_cancel hj']
  have hn : (D:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [he,mul_pow (2^128:ℝ) _ j,div_pow,inv_pow]
  field_simp

set_option exponentiation.threshold 3200 in
theorem test_trunc (h : allBelow (iq L w) 208 = true) (hl : 0 < L)
    (hp : P.length ≤ 14) (hb : b.length ≤ 13) (hd : 0 < D)
    (ht : test L w P b D v i = true) :
    1/2^2900 < signAt v i * trunc (pairAt P b D) (node i) := by
  rw [test,decide_eq_true_eq] at ht
  have he : (scale L D : ℝ) < signAt v i * (samp w P b D i:ℝ) * 2^2900 := by
    unfold signAt; exact_mod_cast ht
  have hs : (0:ℝ) < scale L D := by unfold scale; positivity
  rw [samp_eq h hp hb hd,mul_left_comm,mul_assoc] at he
  apply (div_lt_iff₀ (by positivity : (0:ℝ) < 2^2900)).mpr
  apply (mul_lt_mul_iff_right₀ hs).mp
  simpa only [mul_one] using he

theorem norm_bound {N : ℕ} (hd : 0 < D) (hs : size P ≤ 2^N*D)
    (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) :
    |(C (D:ℝ)⁻¹ * form P).eval t| ≤ 2^N := by
  have hd' : 0 < (D:ℝ) := by exact_mod_cast hd
  rw [eval_mul,eval_C,abs_mul,abs_inv,abs_of_pos hd',inv_mul_le_iff₀ hd',mul_comm (D:ℝ)]
  exact (form_bound (abs_le.mpr ht) _).trans (by exact_mod_cast hs)

set_option exponentiation.threshold 3200 in
theorem sample_sign (h : allBelow (iq L w) 208 = true) (hl : 0 < L)
    (hp : P.length ≤ 14) (hb : b.length ≤ 13) (hd : 0 < D)
    (hs : size P ≤ 2^20*D) (ht : size b ≤ 2^24*D) (hv : |v| = 1)
    (hi : i ≤ 22) (htest : test L w P b D v i = true) :
    allowed (-1) (pairAt P b D) (node i) ∧
    0 < signAt v i * radical (-1) (pairAt P b D) (node i) := by
  constructor
  · intro t h'
    rw [mul_assoc 2]
    exact radicand (small_argument hi (norm_bound hd hs t h'))
  have he := trunc_error (q := pairAt P b D) hi (norm_bound hd hs) (norm_bound hd ht)
  have hn := test_trunc h hl hp hb hd htest
  have hm := mul_le_mul_of_nonneg_left he (abs_nonneg (signAt v i))
  rw [← abs_mul,abs_signAt hv,one_mul,mul_sub] at hm
  linarith [(abs_le.mp hm).2]

end
end SmalePugh.Proof.Sample
end

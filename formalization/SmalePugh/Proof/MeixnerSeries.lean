module

public import SmalePugh.Support.Formula
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Formal kernels for the crossing decomposition (Many, §3)
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Fusion
open SmalePugh.Support.Growth
@[expose] public section


open PowerSeries

abbrev RatPoly := Polynomial ℚ
abbrev PS := PowerSeries RatPoly
abbrev DS := PowerSeries PS
abbrev t : RatPoly := Polynomial.X

variable {R : Type} [CommRing R]

def geo (x : R) : PowerSeries R := mk fun n => x^n

theorem geo_inv (x : R) : geo x * (1 - C x * X) = 1 := by
  rw [mul_sub, mul_one, ← mul_assoc]
  ext n
  cases n with
  | zero => simp [geo, coeff_zero_eq_constantCoeff, constantCoeff_mk]
  | succ n =>
    rw [map_sub, coeff_succ_mul_X, coeff_mul_C, coeff_one, ite_eq_right n.succ_ne_zero]
    simp [geo, coeff_mk, pow_succ]

theorem geo_sq (x : R) (n : ℕ) :
    coeff n ((geo x)^2) = (n+1 : ℕ) * x^n := by
  rw [sq, coeff_mul]
  have h : ∀ p ∈ Finset.antidiagonal n,
      coeff p.1 (geo x) * coeff p.2 (geo x) = x^n := by
    intro p hp
    simp only [geo, coeff_mk, ← pow_add, Finset.mem_antidiagonal.mp hp]
  rw [Finset.sum_congr rfl h, Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]

/-- The coefficient at q encodes a part of size q+1. The factor k+1
in the Meixner kernel is kept outside and used in the pairing. -/
def ratio : PS := (1-X)*geo t
def wave (k : ℕ) : PS := C (1-t) * (geo t ^ 2 * ratio ^ k)
def e (k q : ℕ) : RatPoly := coeff q (wave k)

theorem e_at_one (k q : ℕ) : (e k q).eval 1 = 0 := by
  rw [e, wave, coeff_C_mul]; simp [t]

def graded (a : PS) : Prop := ∀ n, (coeff n a).natDegree ≤ n

theorem graded.mul {a b : PS} (ha : graded a) (hb : graded b) : graded (a*b) := by
  intro n
  rw [coeff_mul]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro p hp
  exact Polynomial.natDegree_mul_le.trans ((Nat.add_le_add (ha p.1) (hb p.2)).trans
    (Finset.mem_antidiagonal.mp hp).le)

theorem graded.pow {a : PS} (ha : graded a) (k : ℕ) : graded (a^k) := by
  induction k with
  | zero =>
    intro n
    rw [pow_zero, coeff_one]
    split <;> simp
  | succ k ih => rw [pow_succ]; exact ih.mul ha

theorem e_degree (k q : ℕ) : (e k q).natDegree ≤ q+1 := by
  have hg : graded (geo t) := by
    intro n
    simp [geo, coeff_mk, t]
  have hr : graded (1-X) := by
    intro n
    rw [map_sub, coeff_one, coeff_X]
    split_ifs <;> simp
  have ht : (1-t).natDegree ≤ 1 := by
    exact (Polynomial.natDegree_sub_le_of_le (m := 1) (n := 1) (by simp) (by simp [t])).trans (by simp)
  rw [e, wave, coeff_C_mul, add_comm]
  exact Polynomial.natDegree_mul_le.trans
    (Nat.add_le_add ht (((hg.pow 2).mul ((hr.mul hg).pow k)) q))

/-- A finite summation identity. The discarded term has the required
order even over a coefficient ring with zero divisors. -/
theorem finite_geo (x : R) (n : ℕ) :
    (1-x)^2 * ∑ k ∈ Finset.range n, ((k+1 : ℕ) : R) * x^k =
      1 - x^n * (1+(n : R)*(1-x)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    push_cast
    ring

end
end SmalePugh.Proof.Fusion
end

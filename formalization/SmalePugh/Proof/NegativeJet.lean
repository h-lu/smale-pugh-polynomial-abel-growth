module

public import SmalePugh.Proof.OuterDecay
import Mathlib.Tactic.Linarith

/-!
# The compensating primitive at a negative site
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Nodes
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Kinetics Gaps Polynomial Generic Real

def impulse (Q : Polynomial ℝ) (a : ℝ) := C (2*a)*integratedAt Q 0

def excess (Q : Polynomial ℝ) (a : ℝ) :=
  Q^2 - (C (Q.eval 0 ^ 2) + impulse Q a)

variable {g Q : Polynomial ℝ} {q n : ℕ} {a c : ℝ}

@[simp] theorem impulse_zero (Q : Polynomial ℝ) (a : ℝ) : (impulse Q a).eval 0 = 0 := by
  simp [impulse]

@[simp] theorem excess_zero (Q : Polynomial ℝ) (a : ℝ) : (excess Q a).eval 0 = 0 := by
  simp [excess]

theorem impulse_deriv (Q : Polynomial ℝ) (a v : ℝ) :
    HasDerivAt (impulse Q a).eval (2*a*Q.eval v) v := by
  simpa only [impulse,derivative_C_mul,deriv_from,eval_mul,eval_C] using
    (impulse Q a).hasDerivAt v

theorem excess_eval (Q : Polynomial ℝ) (a v : ℝ) :
    (excess Q a).eval v = Q.eval v ^ 2 - (Q.eval 0 ^ 2 + (impulse Q a).eval v) := by
  simp only [excess,eval_sub,eval_add,eval_pow,eval_C]

theorem lower_degree (Q : Polynomial ℝ) (a : ℝ) :
    (C (Q.eval 0 ^ 2) + impulse Q a).natDegree ≤ Q.natDegree+1 :=
  (natDegree_add_le _ _).trans (max_le (by simp)
    ((natDegree_C_mul_le _ _).trans (from_degree _ _)))

theorem excess_le (h : Q.natDegree ≤ q) (hq : 1 < q) (a : ℝ) :
    (excess Q a).natDegree ≤ 2*q := by
  have hl := lower_degree Q a
  exact (natDegree_sub_le _ _).trans (max_le (by rw [natDegree_pow]; omega) (by omega))

theorem excess_exact (h : Q.natDegree = q) (hq : 1 < q) (a : ℝ) :
    (excess Q a).natDegree = 2*q ∧ (excess Q a).leadingCoeff = Q.leadingCoeff^2 := by
  have hl := lower_degree Q a
  have ht : (C (Q.eval 0 ^ 2) + impulse Q a).natDegree < (Q^2).natDegree := by
    rw [natDegree_pow]
    omega
  rw [excess,leadingCoeff,natDegree_sub_eq_left_of_natDegree_lt ht,coeff_sub,
    coeff_eq_zero_of_natDegree_lt ht,sub_zero,coeff_natDegree,leadingCoeff_pow,natDegree_pow,h]
  exact ⟨rfl,rfl⟩

def downJet (g Q : Polynomial ℝ) (q : ℕ) (c R d : ℝ) :=
  (C (d^q * R) - C (d^(2*q))*integratedAt g c) +
    C (d^(3*q+2) * (2*R)⁻¹) * zoomPoly (excess Q (g.eval c)) c d

def upJet (Q : Polynomial ℝ) (q : ℕ) (c d : ℝ) :=
  C (d^(2*q+1))*zoomPoly Q c d

theorem up_eval (Q : Polynomial ℝ) (q : ℕ) (c d t : ℝ) :
    (upJet Q q c d).eval t = d^(2*q+1)*Q.eval (zoom c d t) := by
  rw [upJet,eval_mul,eval_C,eval_zoomPoly]

theorem down_eval (g Q : Polynomial ℝ) (q : ℕ) (c R d t : ℝ) :
    (downJet g Q q c R d).eval t =
      (d^q * R - d^(2*q)*(integratedAt g c).eval t) +
      d^(3*q+2) * (2*R)⁻¹ * (excess Q (g.eval c)).eval (zoom c d t) := by
  simp only [downJet,eval_add,eval_sub,eval_mul,eval_C,eval_zoomPoly]

theorem down_mark (g Q : Polynomial ℝ) (q : ℕ) (c R d : ℝ) :
    (downJet g Q q c R d).eval c = d^q*R := by
  simp [down_eval,zoom]

theorem down_degree (g : Polynomial ℝ) (h : Q.natDegree ≤ q) (hq : 1 < q) (c R d : ℝ) :
    (downJet g Q q c R d).natDegree ≤ 2*q+g.natDegree+1 := by
  refine (natDegree_add_le _ _).trans (max_le
    ((natDegree_sub_le _ _).trans (max_le (by rw [natDegree_C]; omega) ?_)) ?_)
  · exact (natDegree_C_mul_le _ _).trans ((from_degree g c).trans (by omega))
  exact (natDegree_C_mul_le _ _).trans ((zoom_degree _ _ _).trans
    ((excess_le h hq _).trans (by omega)))

theorem up_degree (h : Q.natDegree ≤ q) (c d : ℝ) :
    (upJet Q q c d).natDegree ≤ q :=
  (natDegree_C_mul_le _ _).trans ((zoom_degree _ _ _).trans h)

end
end SmalePugh.Proof.Nodes
end

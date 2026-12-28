module

public import SmalePugh.Proof.FactorRoots
import Mathlib.Tactic.Linarith

/-!
# Integer tests for the normalized constraint and the nonzero transverse coefficient
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Weight
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Cub Inverse Polynomial
open scoped ContDiff

namespace Factors


/-- Homogeneous forms evaluated before making the octic monic. -/
def constraint (a : ℕ → ℤ) : ℤ :=
  625*a 8^2*a 5-500*a 8*a 7*a 6+147*a 7^3

def transverse (a : ℕ → ℤ) : ℤ :=
  -2349*a 7^5 + 6750*a 7^3*a 6*a 8 - 37500*a 7*a 8^3*a 4 + 62500*a 8^4*a 3

theorem normalized_relation {p : Polynomial ℝ} {a : ℕ → ℤ}
    (h : ∀ k, p.coeff k = (a k:ℝ)/(a 8:ℝ)) (hd : a 8 ≠ 0)
    (he : constraint a = 0) : Relation p := by
  have h' : (625:ℝ)*(a 8:ℝ)^2*a 5-500*a 8*a 7*a 6+147*(a 7:ℝ)^3 = 0 := by
    unfold constraint at he; exact_mod_cast he
  have hn : (a 8:ℝ) ≠ 0 := by exact_mod_cast hd
  simp only [Relation,h]
  field_simp
  linarith

theorem gamma_formula {p : Polynomial ℝ} {a : ℕ → ℤ}
    (h : ∀ k, p.coeff k = (a k:ℝ)/(a 8:ℝ)) (hd : a 8 ≠ 0) :
    N 1*liftWeights p 3/E 1 1 = (transverse a:ℝ)/(100000*(a 8:ℝ)^5) := by
  have hn : (a 8:ℝ) ≠ 0 := by exact_mod_cast hd
  have hm := E_ne one_ne_zero one_sign
  have hl := N_ne (q := 1) one_ne_zero
  simp only [liftWeights,unscale,independent,Matrix.cons_val,lead,h,transverse]
  push_cast
  field_simp
  ring

theorem normalized_transverse {p : Polynomial ℝ} {a : ℕ → ℤ}
    (h : ∀ k, p.coeff k = (a k:ℝ)/(a 8:ℝ)) (hd : a 8 ≠ 0)
    (hg : transverse a ≠ 0) : liftWeights p 3 ≠ 0 := by
  intro hz
  have h' := gamma_formula h hd
  rw [hz,mul_zero,zero_div] at h'
  have hn : (a 8:ℝ) ≠ 0 := by exact_mod_cast hd
  exact div_ne_zero (show (transverse a:ℝ) ≠ 0 by exact_mod_cast hg) (by positivity) h'.symm

def valid (i j : ℕ) (xs : List ℤ) (ys : List Quad) : Prop :=
  xs.Nodup ∧ signsOf xs 1 = i ∧ signsOf xs (-1) = j ∧ (∀ y ∈ ys, safe y) ∧
    xs.length + 2*ys.length = 8 ∧ icoef xs ys 8 ≠ 0 ∧
    constraint (icoef xs ys) = 0 ∧ transverse (icoef xs ys) ≠ 0

instance (i j : ℕ) (xs : List ℤ) (ys : List Quad) : Decidable (valid i j xs ys) := by
  unfold valid safe; infer_instance

theorem valid.pattern {i j : ℕ} {xs : List ℤ} {ys : List Quad}
    (hv : valid i j xs ys) :
    ∃ p S, Pattern p S ∧ (side S 1).encard = i ∧ (side S (-1)).encard = j := by
  obtain ⟨hx,hi,hj,hy,hd,h₈,hr,hg⟩ := hv
  let a := icoef xs ys
  let p := C (a 8:ℝ)⁻¹*lin xs ys
  have hn : (a 8:ℝ) ≠ 0 := by exact_mod_cast h₈
  have hc (k : ℕ) : p.coeff k = (a k:ℝ)/(a 8:ℝ) := by
    unfold p; rw [coeff_C_mul,int_coeff,inv_mul_eq_div]
  have hp : p.natDegree ≤ 8 := by
    unfold p; rw [natDegree_C_mul (inv_ne_zero hn)]
    exact (lin_deg _ _).trans_eq hd
  have hl : p.coeff 8 = 1 := (hc 8).trans (div_self hn)
  refine ⟨p,reals xs,⟨natDegree_eq_of_le_of_coeff_ne_zero hp (hl ▸ one_ne_zero),
    monic_of_natDegree_le_of_coeff_eq_one _ hp hl,normalized_relation hc h₈ hr,
    normalized_transverse hc h₈ hg,reals_finite xs,?_,?_⟩,?_,?_⟩
  · intro r
    simp only [p,eval_mul,eval_C,mul_eq_zero,or_iff_right (inv_ne_zero hn),lin_roots xs hy]
  · intro r h
    unfold p; rw [derivative_C_mul,eval_mul,eval_C]
    exact mul_ne_zero (inv_ne_zero hn) (lin_simple hx hy r h)
  · simpa [hi] using sign_card hx 1
  simpa [hj] using sign_card hx (-1)

end Factors

end
end SmalePugh.Proof.Weight
end

module

public import SmalePugh.Proof.IntegerLists
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Exact integration by symmetric sums on a finite polynomial space
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Sample
open SmalePugh.Support
@[expose] public section

open Polynomial Moments


def iq (L : ℤ) (w : List ℤ) (j : ℕ) : Bool :=
  decide ((2*(j:ℤ)+1)*isum (fun i v => v*(i:ℤ)^(2*j)) 0 w = L)

def sampled (w : List ℤ) (f : ℝ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range w.length, (entry w i:ℝ)*(f i + f (-↑i))

variable {L : ℤ} {w : List ℤ}

theorem sampled_power (h : allBelow (iq L w) 208 = true)
    (n : ℕ) (hn : n ≤ 415) :
    sampled w (fun t => t^n) = L * ∫ t in (-1:ℝ)..1, t^n := by
  rw [integral_pow,pow_succ (-1:ℝ)]
  rcases Nat.even_or_odd n with he|ho
  · rw [he.neg_pow,one_pow,one_pow]
    obtain ⟨j,hj⟩ := he
    rw [← two_mul] at hj
    have hs := (allBelow_iff _ _).mp h j (by omega)
    rw [iq,decide_eq_true_eq] at hs
    have hs' := congrArg (Int.cast (R := ℝ)) hs
    rw [Int.cast_mul,isum_spec] at hs'
    push_cast at hs'
    rw [← hs',hj,sampled]
    simp only [Even.neg_pow (even_two_mul _),mul_add,Finset.sum_add_distrib]
    push_cast
    field_simp
    ring
  simp [sampled,ho.neg_pow]

theorem sampled_integral (h : allBelow (iq L w) 208 = true)
    {p : Polynomial ℝ} (hp : p.natDegree ≤ 415) :
    sampled w (fun t => p.eval t) = L * ∫ t in (-1:ℝ)..1, p.eval t := by
  have hf (x : ℝ) : p.eval x =
      ∑ j ∈ Finset.range (p.natDegree+1), p.coeff j * x^j := by
    conv => lhs; rw [p.as_sum_range_C_mul_X_pow]
    simp only [eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
  simp only [sampled,hf,← Finset.sum_add_distrib,Finset.mul_sum]
  rw [Finset.sum_comm,intervalIntegral.integral_finsetSum (f := fun j t => p.coeff j * t^j) (fun j _ =>
    (continuous_const.mul (continuous_id'.pow j)).intervalIntegrable _ _),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [intervalIntegral.integral_const_mul,mul_left_comm (L:ℝ),← sampled_power h j
    (by rw [Finset.mem_range] at hj; omega),sampled,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

def imom (w P b : List ℤ) (j : ℕ) : ℤ :=
  isum (fun k v =>
    v*(ival k b * ival k P ^ j + ival (-↑k) b * ival (-↑k) P ^ j)) 0 w

theorem imom_spec (h : allBelow (iq L w) 208 = true)
    {P b : List ℤ} (hp : P.length ≤ 14) (hb : b.length ≤ 13)
    {j : ℕ} (hj : j ≤ 31) :
    (imom w P b j:ℝ) = L * moment (-1) (form P,form b) j := by
  have hd : (form b * form P ^ j).natDegree ≤ 415 :=
    natDegree_mul_le.trans <| (Nat.add_le_add (form_deg b)
      (natDegree_pow_le.trans (Nat.mul_le_mul hj ((form_deg P).trans
        (show P.length-1 ≤ 13 by omega))))).trans (by omega)
  have hh := sampled_integral h hd
  rw [imom,isum_spec,moment]
  have ep (l : List ℤ) (i : ℕ) : (form l).eval (i:ℝ) = (ival i l:ℝ) := by simpa using form_eval (↑i) l
  have en (l : List ℤ) (i : ℕ) : (form l).eval (-↑i) = (ival (-↑i) l:ℝ) := by simpa using form_eval (-↑i) l
  simpa only [sampled,eval_mul,eval_pow,ep,en,Int.cast_add,Int.cast_pow,Int.cast_mul] using hh


end
end SmalePugh.Proof.Sample
end

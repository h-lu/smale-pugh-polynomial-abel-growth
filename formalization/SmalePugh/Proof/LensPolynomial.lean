module

public import SmalePugh.Proof.PolynomialPlane
public import SmalePugh.Support.Lens
import Mathlib.Tactic.Linarith

/-!
# Polynomial restriction to the parabola and the two degree bounds

Write every power of t on z = t(1-t) as t^(i mod 2)(t-z)^(i/2).
An adjustable constant removes the obstruction to division by 1-2t.
-/

set_option autoImplicit false
noncomputable section
namespace SmalePugh.Proof
open Support Support.Planar Support.Flow Support.Lens
@[expose] public section

theorem represented_val {p : BiPoly} {d : ℕ} (h : p.totalDegree ≤ d) :
    Represented (fun z => val p z.1 z.2) d := ⟨p,h,fun _ => rfl⟩

theorem represented_k : Represented (fun z => k z.1) 2 :=
  Represented.first.mul ((Represented.const 1).sub Represented.first)

theorem represented_dk : Represented (fun z => dk z.1) 1 :=
  (Represented.const 1).sub ((Represented.const 2).mul Represented.first)

namespace Lens
variable {r : ℕ}

open MvPolynomial in
theorem on_parabola (p : Polynomial ℝ) (hd : p.natDegree ≤ 2*r) :
    ∃ R : BiPoly, R.totalDegree ≤ r ∧ ∀ t, val R t (k t) = p.eval t := by
  let b : ℕ → BiPoly := fun i => C (p.coeff i) * X 0^(i%2) * (X 0 - X 1)^(i/2)
  refine ⟨∑ i ∈ p.support, b i,totalDegree_finsetSum_le ?_,?_⟩
  · intro i hi
    have hi' := (Polynomial.le_natDegree_of_mem_supp _ hi).trans hd
    have h : (X 0 - X 1 : BiPoly).totalDegree ≤ 1 :=
      (totalDegree_sub _ _).trans (by simp)
    exact (totalDegree_mul _ _).trans ((Nat.add_le_add
      ((totalDegree_mul _ _).trans (Nat.add_le_add (totalDegree_C _).le (totalDegree_pow _ _)))
      ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ h))).trans
      (by rw [totalDegree_X]; omega))
  · intro t
    rw [val,map_sum,Polynomial.eval_eq_sum,Polynomial.sum_def]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [b,map_mul,map_pow,eval_C,map_sub,eval_X]
    change p.coeff i * t^(i%2) * (t - k t)^(i/2) = _
    rw [show t - k t = t^2 by unfold k; ring,mul_assoc,← pow_mul,← pow_add,Nat.mod_add_div]

open Polynomial in
theorem restriction (hr : 2 ≤ r) {p : Polynomial ℝ} (hd : p.natDegree ≤ 2*r+1) :
    ∃ R S, Restrict r R S (fun t => p.eval t) := by
  let s := -4*p.eval (1/2)
  let K : Polynomial ℝ := X*(1-X)
  have hk (t : ℝ) : K.eval t = k t := by simp [K,k]
  have hK : K.natDegree ≤ 2 :=
    natDegree_mul_le.trans (Nat.add_le_add (natDegree_X.le)
      (show (1-X : Polynomial ℝ).natDegree ≤ 1 from (natDegree_sub_le _ _).trans (by simp)))
  let F := p + K*C s
  have hF : F.natDegree ≤ 2*r+1 :=
    (natDegree_add_le _ _).trans (max_le hd ((natDegree_mul_C_le _ _).trans (hK.trans (by omega))))
  have hroot : F.IsRoot (1/2) := by
    unfold IsRoot F
    rw [eval_add,eval_mul,hk,eval_C]
    unfold k s
    ring
  obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr hroot
  have hdq : q.natDegree ≤ 2*r := by
    by_cases h : q = 0
    · simp [h]
    · rw [hq,natDegree_mul (X_sub_C_ne_zero _) h,natDegree_X_sub_C] at hF
      omega
  obtain ⟨R,hR,he⟩ := on_parabola (r := r) (C (-1/2)*q)
    ((natDegree_C_mul_le _ _).trans hdq)
  refine ⟨R,MvPolynomial.C s,hR,by simp,fun t => ?_⟩
  have ht := congrArg (Polynomial.eval t) hq
  simp only [F,eval_add,eval_mul,hk,eval_C,eval_sub,eval_X] at ht
  rw [he,eval_mul,eval_C,show val (MvPolynomial.C s) t (k t) = s from MvPolynomial.eval_C s,dk]
  linear_combination -ht

open Polynomial in
theorem coefficient (hr : 2 ≤ r) (pos : Bool) {p : Polynomial ℝ}
    (hd : p.natDegree ≤ allowed r pos) :
    ∃ R S, Restrict r R S (fun t => -(if pos then k t else 1) * p.eval t) := by
  cases pos
  · simpa only [eval_neg,Bool.false_eq_true,ite_false,neg_mul,one_mul] using
      restriction hr (p := -p) (by simpa [allowed] using hd)
  · have hk : (X*(1-X) : Polynomial ℝ).natDegree ≤ 2 :=
      natDegree_mul_le.trans (Nat.add_le_add (natDegree_X.le)
        (show (1-X : Polynomial ℝ).natDegree ≤ 1 from (natDegree_sub_le _ _).trans (by simp)))
    have hdeg : (-(X*(1-X))*p).natDegree ≤ 2*r+1 :=
      natDegree_mul_le.trans (by rw [natDegree_neg]; simp only [allowed,ite_true] at hd; omega)
    simpa only [eval_neg,eval_mul,eval_sub,eval_one,eval_X,ite_true,k] using restriction hr hdeg

theorem realize_field {p : Pair} {pos : Bool} (hr : 2 ≤ r) {c : Coefficients}
    (h : Data p pos r c) (α M e : ℝ) :
    ∃ f g, DegreeField f g (bound r pos) ∧ field f g = lens c pos α M e := by
  let d := if pos then 2 else 3
  have he : bound r pos = r+d := by cases pos <;> rfl
  have hv : Represented (multiplier pos e M) d := by
    have ht := represented_k.sub Represented.second
    cases pos
    · exact ((Represented.second.mul ht).mul (Represented.const e⁻¹)).sub (Represented.const M)
    · exact ht.mul (Represented.const e⁻¹)
  have hw : Represented (w α) 2 :=
    ((Represented.const (1+α)).mul Represented.second).sub ((Represented.const α).mul represented_k)
  have hx := (hv.mul hw).add ((Represented.const e).mul
    ((hv.mul (represented_val h.1.1)).add (represented_val h.2.1)))
  have hy := ((hv.mul Represented.second).mul represented_dk).add
    (((Represented.const e).mul Represented.second).mul
      ((hv.mul (represented_val h.1.2.1)).add (represented_val h.2.2.1)))
  rw [he]
  obtain ⟨f,g,hfg,hh⟩ := (hx.mono (show _ ≤ r+d by omega)).pair (hy.mono (by omega))
  exact ⟨f,g,hfg,funext hh⟩

theorem polynomialLift : PolynomialLift := by
  intro p pos r hr hd
  obtain ⟨R₀,S₀,h₀⟩ := coefficient hr pos hd.2
  obtain ⟨R₁,S₁,h₁⟩ := coefficient hr pos hd.1
  exact ⟨⟨⟨R₀,S₀,R₁,S₁⟩,h₀,h₁⟩,fun c h α M _ e _ => realize_field hr h α M e⟩

end Lens
end
end SmalePugh.Proof
end

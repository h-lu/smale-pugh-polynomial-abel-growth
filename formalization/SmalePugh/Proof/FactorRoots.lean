module

public import SmalePugh.Proof.OcticFactors
import Mathlib.Tactic.Linarith

/-!
# The real roots of the integral products and their sign counts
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


def reals (xs : List ℤ) : Set ℝ := (fun i : ℤ => (i:ℝ)) '' (xs.toFinset : Set ℤ)

def signsOf (xs : List ℤ) (s : ℤ) := (xs.filter (fun i => decide (0 < s*i))).length

theorem reals_finite (xs : List ℤ) : (reals xs).Finite :=
  xs.toFinset.finite_toSet.image _

theorem sign_card {xs : List ℤ} (hx : xs.Nodup) (s : ℤ) :
    (side (reals xs) s).encard = signsOf xs s := by
  let l := xs.filter (fun i => decide (0 < s*i))
  have he : side (reals xs) s = reals l := by
    ext r
    constructor
    · rintro ⟨⟨i,hi,rfl⟩,hs⟩
      refine ⟨i,?_,rfl⟩
      simp only [l,Finset.mem_coe,List.mem_toFinset,List.mem_filter,decide_eq_true_eq] at *
      exact ⟨hi,by exact_mod_cast hs⟩
    rintro ⟨i,hi,rfl⟩
    simp only [l,Finset.mem_coe,List.mem_toFinset,List.mem_filter,decide_eq_true_eq] at hi
    exact ⟨⟨i,by simpa using hi.1,rfl⟩,by dsimp; exact_mod_cast hi.2⟩
  have hn : l.Nodup := hx.filter _
  rw [he,reals,Int.cast_injective.encard_image,encard_coe_eq_coe_finsetCard,
    List.toFinset_card_of_nodup hn]
  rfl

theorem poly_pos {y : Quad} (h : safe y) (r : ℝ) : 0 < (poly y).eval r := by
  have ha : 0 < (y.1:ℝ) := by exact_mod_cast h.1
  have hb : (y.2.1:ℝ)^2 < 4*(y.1:ℝ)*(y.2.2:ℝ) := by exact_mod_cast h.2
  apply pos_of_mul_pos_right (a := 4*(y.1:ℝ)) _ (by positivity)
  simp only [poly,eval_add,eval_mul,eval_C,eval_X,eval_pow]
  nlinarith [sq_nonneg (2*(y.1:ℝ)*r+y.2.1)]

theorem quad_pos {ys : List Quad} (h : ∀ y ∈ ys, safe y) (r : ℝ) : 0 < (quad ys).eval r := by
  induction ys with
  | nil => simp [quad]
  | cons y ys ih =>
    rw [quad,eval_mul]
    exact mul_pos (poly_pos (h y (by simp)) _) (ih (fun x hx => h x (by simp [hx])))

theorem lin_roots (xs : List ℤ) {ys : List Quad} (h : ∀ y ∈ ys, safe y) (r : ℝ) :
    (lin xs ys).eval r = 0 ↔ r ∈ reals xs := by
  induction xs with
  | nil => simpa [lin,reals] using (quad_pos h r).ne'
  | cons x xs ih =>
    rw [lin,eval_mul,mul_eq_zero,eval_sub,eval_X,eval_C,sub_eq_zero,ih]
    simp [reals,image_insert_eq]

theorem lin_simple {xs : List ℤ} {ys : List Quad} (hx : xs.Nodup) (hy : ∀ y ∈ ys, safe y)
    (r : ℝ) (hr : r ∈ reals xs) : (lin xs ys).derivative.eval r ≠ 0 := by
  induction xs with
  | nil => simp [reals] at hr
  | cons x xs ih =>
    have hu : (x:ℝ) ∉ reals xs := by
      simp [reals,(List.nodup_cons.mp hx).1]
    rw [lin,derivative_mul,derivative_X_sub_C,one_mul,eval_add,eval_mul,eval_sub,eval_X,eval_C]
    by_cases hh : r = x
    · subst r
      rw [sub_self,zero_mul,add_zero]
      exact mt (lin_roots xs hy _).mp hu
    have hr' : r ∈ reals xs := by simpa [reals,image_insert_eq,hh] using hr
    rw [(lin_roots xs hy _).mpr hr',zero_add]
    exact mul_ne_zero (sub_ne_zero.mpr hh) (ih (List.nodup_cons.mp hx).2 hr')

end Factors

end
end SmalePugh.Proof.Weight
end

module

public import SmalePugh.Proof.LevelRadical
import Mathlib.Tactic.Linarith

/-!
# Two polynomial variations with disjoint degree ranges at the limiting shape
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Scales
open SmalePugh.Support
@[expose] public section


open Polynomial Support.Moments

variable {M k n : ℕ} {H U : Polynomial ℝ}

theorem degree_right (a : ℝ) : (C a-X).natDegree = 1 := by
  rw [natDegree_sub_eq_right_of_natDegree_lt (by simp),natDegree_X]

theorem degree_one : (1-X : Polynomial ℝ).natDegree = 1 := by
  simpa using degree_right 1

theorem one_ne : (1-X : Polynomial ℝ) ≠ 0 := by
  intro h
  simpa [h] using degree_one

theorem degree_W (h : 0 < M) : (W M).natDegree = M := by
  rw [W,natDegree_mul (pow_ne_zero _ X_ne_zero) one_ne,natDegree_X_pow,degree_one]
  omega

def vecPoly (n : ℕ) : Vec n →ₗ[ℝ] Polynomial ℝ where
  toFun := poly
  map_add' := by
    intros
    simp [poly,add_mul,Finset.sum_add_distrib]
  map_smul' := by
    intros
    simp [poly,smul_eq_C_mul,Finset.mul_sum,mul_assoc]

def frame (n : ℕ) : Vec n →ₗ[ℝ] Polynomial ℝ where
  toFun x := X*(1-X)*vecPoly n x
  map_add' := by intros; simp [mul_add]
  map_smul' := by intros; simp

theorem frame_value (x : Vec n) : frame n x = X*(1-X)*poly x := rfl

theorem frame_ends (x : Vec n) : ends 0 (frame n x) := by
  simp [ends,frame_value]

theorem frame_degree (x : Vec n) : (frame n x).natDegree ≤ n+1 := by
  cases n with
  | zero => simp [frame_value,poly]
  | succ n =>
    rw [frame_value]
    have hd : (X*(1-X) : Polynomial ℝ).natDegree = 2 := by
      rw [natDegree_mul X_ne_zero one_ne,natDegree_X,degree_one]
    exact natDegree_mul_le.trans (by have := degree_poly x; omega)

abbrev Space (n : ℕ) := Vec n × Vec n

def direction (H : Polynomial ℝ) (k n : ℕ) : Space n →ₗ[ℝ] Polynomial ℝ where
  toFun x := H^k*frame n x.1-frame n x.2
  map_add' := by intros; simp [mul_add]; ring
  map_smul' := by intros; simp [smul_sub]

theorem dir_value (x : Space n) :
    direction H k n x = H^k*frame n x.1-frame n x.2 := rfl

theorem dir_ends (x : Space n) : ends 0 (direction H k n x) := by
  simp [ends,dir_value,frame_value]

theorem dir_degree (hM : 0 < M) (x : Space (k*M)) :
    (direction (W M) k (k*M) x).natDegree ≤ 2*(k*M)+1 := by
  rw [dir_value]
  refine (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans ?_) ?_)
  · rw [natDegree_pow,degree_W hM]
    have := frame_degree x.1
    omega
  · have := frame_degree x.2
    omega

theorem vec_zero {x : Vec n} (h : poly x = 0) : x = 0 := by
  funext i
  simpa only [h,coeff_zero,Pi.zero_apply] using (poly_entry x i).symm

theorem dir_faithful (hM : 0 < M) {x : Space (k*M)}
    (h : direction (W M) k (k*M) x = 0) : x = 0 := by
  rw [dir_value,frame_value,frame_value,sub_eq_zero,mul_left_comm] at h
  have he := mul_left_cancel₀ (mul_ne_zero X_ne_zero one_ne) h
  have hx : poly x.1 = 0 := by
    by_contra h₁
    have hw : W M ≠ 0 := by
      intro h
      have := degree_W hM
      rw [h,natDegree_zero] at this
      omega
    have hd := congrArg natDegree he
    rw [natDegree_mul (pow_ne_zero _ hw) h₁,natDegree_pow,degree_W hM] at hd
    have hh : 0 < k*M := by
      by_contra! hz
      have he' : IsEmpty (Fin (k*M)) := by rw [show k*M = 0 by omega]; infer_instance
      exact h₁ (by simp [poly])
    have hx' : (poly x.2).natDegree < k*M := by
      generalize x.2 = v
      generalize k*M = p at hh v ⊢
      cases p with
      | zero => omega
      | succ p => exact Nat.lt_succ_of_le (degree_poly v)
    omega
  rw [hx,mul_zero] at he
  exact Prod.ext (vec_zero hx) (vec_zero he.symm)


/-- Remove at most one coordinate per multiple of the degree of the shape. -/
def obstruction (M k : ℕ) : Space (k*M) →ₗ[ℝ] Vec (2*k+1) where
  toFun x i := (direction (W M) k (k*M) x).coeff (M*(i.val+1))
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp

theorem separate {Z : ℝ} (hM : 0 < M) {x : Space (k*M)}
    (ho : obstruction M k x = 0)
    (hr : ∀ z : ℝ, Z < z → response (W M) (direction (W M) k (k*M) x) z = 0) :
    x = 0 := by
  let U := direction (W M) k (k*M) x
  have he : ends 0 U := dir_ends x
  apply dir_faithful hM
  change U = 0
  by_cases hd : U.derivative = 0
  · have hh := he.1
    rw [eq_C_of_derivative_eq_zero hd,eval_C] at hh
    rw [eq_C_of_derivative_eq_zero hd,hh,map_zero]
  have h : M ∣ U.natDegree := by
    have hn : U.natDegree ≠ 0 := mt derivative_eq_zero.mpr hd
    have aux {m : ℕ} (h : M = m+1) : M ∣ U.natDegree := by
      have hv := from_response he hr
      rw [h] at hv
      have ha := degree_divides hd hv
      rwa [natDegree_derivative,Nat.sub_add_cancel (by omega),← h] at ha
    exact aux (m := M-1) (by omega)
  obtain ⟨j,hj⟩ := h
  have hu : U.natDegree ≠ 0 := mt derivative_eq_zero.mpr hd
  have hj' : 0 < j := Nat.pos_of_ne_zero (by intro hj'; simp [hj'] at hj; exact hu hj)
  have ht : j ≤ 2*k+1 := by
    apply Nat.le_of_mul_le_mul_left _ hM
    rw [← hj,mul_add,mul_one,mul_comm M,mul_assoc]
    exact (dir_degree hM x).trans (by omega)
  have hz : U.coeff (M*((j-1)+1)) = 0 := congrFun ho ⟨j-1,by omega⟩
  rw [Nat.sub_add_cancel hj',← hj] at hz
  exact (hu (by rw [leadingCoeff_eq_zero.mp hz,natDegree_zero])).elim


end
end SmalePugh.Proof.Scales
end

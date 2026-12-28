module

public import SmalePugh.Proof.PolynomialOrders
import Mathlib.Tactic.Linarith

/-!
# The seventh-order model and the transverse spread polynomial
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Weight
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Cub Inverse Polynomial
open scoped ContDiff


def model7 (t : ℝ) : Polynomial ℝ := (X-1)^7*(X-C t)

def defect (p : Polynomial ℝ) : ℝ :=
  p.coeff 5-4/5*p.coeff 7*p.coeff 6+147/625*p.coeff 7^3

theorem defect_zero (p : Polynomial ℝ) : defect p = 0 ↔ Relation p := by
  unfold defect Relation
  constructor <;> intro h <;> linarith

theorem model_coeff (t : ℝ) (j : ℕ) :
    (model7 t).coeff (j+1) =
      (-1:ℝ)^(7-j)*(Nat.choose 7 j:ℝ) - (-1:ℝ)^(7-(j+1))*(Nat.choose 7 (j+1):ℝ)*t := by
  rw [model7,mul_sub,coeff_sub,coeff_mul_X,coeff_mul_C,
    show (X-1 : Polynomial ℝ) = X+C (-1) by simp [sub_eq_add_neg],
    coeff_X_add_C_pow,coeff_X_add_C_pow]

theorem model_defect (t : ℝ) : defect (model7 t) = -7/625*spreadPoly t := by
  unfold defect
  rw [model_coeff t 4,model_coeff t 6,model_coeff t 5]
  norm_num [Nat.choose,spreadPoly]
  ring

theorem model_taylor (t : ℝ) :
    taylor 1 (model7 t) = X^8+C (1-t)*X^7 := by
  simp only [model7,taylor_mul,taylor_pow,map_sub,taylor_one,taylor_X,taylor_C,map_one]
  ring

theorem model_root :
    ∃ t ∈ Ioo (3:ℝ) 4, spreadPoly t = 0 := by
  have h : (0:ℝ) ∈ Icc (spreadPoly 3) (spreadPoly 4) := by
    norm_num [spreadPoly]
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc (by norm_num : (3:ℝ) ≤ 4)
    (show ContinuousOn spreadPoly (Icc 3 4) by unfold spreadPoly; fun_prop) h
  refine ⟨t,⟨lt_of_le_of_ne ht.1 ?_,lt_of_le_of_ne ht.2 ?_⟩,he⟩
  · intro hx; subst t; norm_num [spreadPoly] at he
  intro hx; subst t; norm_num [spreadPoly] at he

theorem spread_deriv (t : ℝ) :
    HasDerivAt spreadPoly (63*t^2-118*t-38) t := by
  unfold spreadPoly
  convert ((((hasDerivAt_id' t).pow 3).const_mul 21).sub
    (((hasDerivAt_id' t).pow 2).const_mul 59) |>.sub
    ((hasDerivAt_id' t).const_mul 38) |>.sub_const 172) using 1
  ring

theorem spread_simple {t : ℝ} (ht : t ∈ Ioo (3:ℝ) 4) : deriv spreadPoly t ≠ 0 := by
  rw [(spread_deriv t).deriv]
  nlinarith [ht.1,sq_nonneg (t-3)]

theorem one_sign : (1:ℝ) ∈ signs := Or.inl rfl

def model_v (t : ℝ) := unscale 1 1 (independent (model7 t))

theorem model_gamma {t : ℝ} (ht : spreadPoly t = 0) :
    N 1*model_v t 3/E 1 1 = -(38778*t^2-32083*t+74097)/54880 := by
  have he : N 1*model_v t 3/E 1 1 =
      -(38778*t^2-32083*t+74097)/54880+
        (783*t^2/700000+12123*t/612500+140913/2143750)*spreadPoly t := by
    simp only [model_v,unscale,independent,Matrix.cons_val,lead]
    rw [model_coeff t 6,model_coeff t 5,model_coeff t 3,model_coeff t 2]
    norm_num [Nat.choose,spreadPoly,E,N]
    ring
  rwa [ht,mul_zero,add_zero] at he

theorem gamma_ne {t : ℝ} (ht : spreadPoly t = 0) : model_v t 3 ≠ 0 := by
  intro hn
  have h := model_gamma ht
  rw [hn,mul_zero,zero_div] at h
  nlinarith [sq_nonneg (2*t-1),sq_nonneg t,sq_nonneg (t-1)]

end
end SmalePugh.Proof.Weight
end

module

public import SmalePugh.Proof.SquaredChart
import Mathlib.Tactic.Linarith

/-!
# Reference trajectories and dilation back to the prescribed quadratic coefficient
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Generic
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Real Polynomial Kinetics Scalar

variable {g P : Polynomial ℝ} {h σ l z : ℝ} {U : ℝ → ℝ}

def squares (P : Polynomial ℝ) (t : ℝ) := P.eval t ^ 2

theorem square_rate (g P : Polynomial ℝ) {t : ℝ} (ht : 0 ≤ P.eval t) :
    HasDerivAt (squares P) (drift (RationalPair g P) 1 t (squares P t)) t := by
  convert (P.hasDerivAt t).pow 2 using 1
  · rfl
  simp [drift,RationalPair,squares,sqrt_sq ht]
  ring

theorem square_reference (g : Polynomial ℝ) (hp : PositiveLoop P) :
    Reference (RationalPair g P) 1 (squares P) := by
  exact ⟨by simp [squares,hp.1],fun t _ => sq_nonneg _,
    ⟨rfl,(P.continuous.pow 2).continuousOn,fun t ht =>
      (square_rate g P (positive_at hp ht).le).hasDerivWithinAt⟩⟩

theorem StateChart.stretch {p : Pair} {F X : RHS} {κ : ℝ}
    (ht : StateChart p F X κ) (hh : 0 < h) :
    StateChart (rescale h p) F (fun t z => h*X t z) κ := by
  refine ⟨fun z hz => by rw [ht.equal _ hz],?_,?_⟩
  · intro t ht' x hx y hy he
    dsimp only
    rw [mul_left_comm κ h,mul_left_comm κ h]
    exact mul_lt_mul_of_pos_left (ht.strict t ht' hx hy he) hh
  exact fun a ha b hb z Z hZ hp => solves_rescale hh.ne' (ht.solves a ha b hb z Z hZ hp)

def quadratic (g P : Polynomial ℝ) (h : ℝ) := RationalPair (C h * g) P

def shrink (P : Polynomial ℝ) (h : ℝ) := C (1/h)*P

theorem scale_quadratic (g P : Polynomial ℝ) (hh : 0 < h) :
    rescale h (quadratic g P h) = RationalPair g (shrink P h) := by
  have hc : C (1/h) * C h = (1:Polynomial ℝ) := by
    rw [← map_mul,one_div,inv_mul_cancel₀ hh.ne',map_one]
  have he : C (1/h^2) = (C (1/h) : Polynomial ℝ)^2 := by rw [← map_pow,div_pow,one_pow]
  simp only [rescale,quadratic,RationalPair,shrink,derivative_C_mul,he]
  congr 1
  · linear_combination (-(C (1/h)*P*g)) * hc
  · rw [← mul_assoc,hc,one_mul]

theorem shrink_positive (hh : 0 < h) (hp : PositiveLoop P) : PositiveLoop (shrink P h) := by
  simp only [PositiveLoop,shrink,eval_mul,eval_C]
  exact ⟨by rw [hp.1],fun t ht => mul_pos (one_div_pos.mpr hh) (hp.2 t ht)⟩

theorem quadratic_chart (hh : 0 < h) (hl : 0 < l) (hσ : σ ∈ signs)
    (hu : Reference (quadratic g P h) σ U) :
    StateChart (RationalPair g (shrink P h))
      (kernelField false (speed (quadratic g P h) σ l) (height U l))
      (fun t z => h*secondX U l σ t z) (-σ) := by
  rw [← scale_quadratic _ _ hh]
  exact (second_chart hσ hl hu).stretch hh

theorem quadratic_lower (hh : 0 < h) (hl : 0 < l) (hp : PositiveLoop P) (hz : 0 < z) :
    Slot (lower (base (shrink P h))) (fun t z => h*secondX (squares P) l 1 t z) z := by
  have h₀ := positive_at hp left_mem_uIcc
  have hk : P.eval 0 < √(P.eval 0 ^ 2 + l^2*z) :=
    (lt_sqrt h₀.le).mpr (lt_add_of_pos_right _ (by positivity))
  change h * (1 / √(P.eval 0 ^ 2 + l^2*z)) ∈ Ioo (0:ℝ) (base (shrink P h))
  simp only [base,shrink,eval_mul,eval_C]
  rw [mul_inv_rev,one_div h,inv_inv,mul_comm _ h]
  exact ⟨by positivity,mul_lt_mul_of_pos_left ((one_div_lt_one_div_of_lt h₀ hk).trans_eq (one_div _)) hh⟩

theorem quadratic_negative (hh : 0 < h) (hu : 0 ≤ U 0) (hl : 0 < l) (hz : 0 < z) :
    Slot (outer (-1) 0) (fun t z => h*secondX U l (-1) t z) z := by
  change 0 < -1 * (h * (-1 / √(U 0 + l^2*z)))
  rw [neg_div, mul_neg,neg_one_mul,neg_neg]
  positivity

end
end SmalePugh.Proof.Generic
end

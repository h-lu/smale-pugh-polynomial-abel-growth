module

public import SmalePugh.Proof.FirstChart
import Mathlib.Tactic.Linarith

/-!
# The squared reciprocal change above a nonnegative reference path
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Generic
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Kinetics Real Polynomial

def drift (p : Pair) (σ t y : ℝ) :=
  -2*p.1.eval t - 2*σ*p.2.eval t*√y

def speed (p : Pair) (σ l t : ℝ) := -2*σ*p.2.eval t/l

def height (U : ℝ → ℝ) (l t : ℝ) := √(U t)/l

def secondX (U : ℝ → ℝ) (l σ t z : ℝ) := σ / √(U t + l^2*z)

structure Reference (p : Pair) (σ : ℝ) (U : ℝ → ℝ) : Prop where
  ends : U 0 = U 1
  nonneg : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ U t
  law : Follows (drift p σ) 0 1 (U 0) U

variable {p : Pair} {U Z : ℝ → ℝ} {a b z l σ : ℝ}

theorem root_increment {u : ℝ} (hl : 0 < l) (hu : 0 ≤ u) (_hz : 0 < z) :
    √(u+l^2*z) = √u + l * kernel false z (√u/l) := by
  have he : u+l^2*z = l^2*(z+(√u/l)^2) := by
    rw [div_pow,sq_sqrt hu]
    field_simp
    ring
  rw [he,sqrt_mul (sq_nonneg _),sqrt_sq hl.le,kernel,ite_eq_right (by decide),
    mul_sub,mul_div_cancel₀ _ hl.ne']
  ring

theorem second_drift (hl : 0 < l) (hh : ∀ t ∈ uIcc a b, 0 ≤ U t)
    (hU : ∀ t ∈ uIcc a b, HasDerivWithinAt U (drift p σ t (U t)) (uIcc a b) t)
    (hZ : Follows (kernelField false (speed p σ l) (height U l)) a b z Z)
    (hz : ∀ t ∈ uIcc a b, 0 < Z t) (t : ℝ) (ht : t ∈ uIcc a b) :
    HasDerivWithinAt (fun t => U t + l^2*Z t) (drift p σ t (U t+l^2*Z t)) (uIcc a b) t := by
  convert (hU t ht).add ((hZ.2.2 t ht).const_mul (l^2)) using 1
  rw [drift,drift,root_increment hl (hh t ht) (hz t ht),kernelField,speed,height]
  field_simp
  ring

theorem second_solution (hσ : σ ∈ signs) (hl : 0 < l)
    (hh : ∀ t ∈ uIcc a b, 0 ≤ U t)
    (hU : ∀ t ∈ uIcc a b, HasDerivWithinAt U (drift p σ t (U t)) (uIcc a b) t)
    (hZ : Follows (kernelField false (speed p σ l) (height U l)) a b z Z)
    (hz : ∀ t ∈ uIcc a b, 0 < Z t) :
    Solves p a b (secondX U l σ a z) (fun t => secondX U l σ t (Z t)) := by
  have h₁ (t) (ht : t ∈ uIcc a b) : 0 < U t+l^2*Z t :=
    add_pos_of_nonneg_of_pos (hh t ht) (mul_pos (sq_pos_of_pos hl) (hz t ht))
  have he (t) (ht : t ∈ uIcc a b) :
      HasDerivWithinAt (fun t => secondX U l σ t (Z t))
        (velocity p t (secondX U l σ t (Z t))) (uIcc a b) t := by
    have hv := h₁ t ht
    have hx := sqrt_pos_of_pos hv
    have hd := (second_drift hl hh hU hZ hz t ht).sqrt hv.ne'
    convert (hd.inv hx.ne').const_mul σ using 1
    · ext
      simp [secondX,div_eq_mul_inv]
    simp [velocity,secondX,drift]
    rcases sign_cases hσ with rfl|rfl <;> field_simp <;> ring
  exact ⟨by simp only [hZ.1],fun _ ht => (he _ ht).continuousWithinAt,he⟩

theorem second_chart (hσ : σ ∈ signs) (hl : 0 < l) (h : Reference p σ U) :
    StateChart p (kernelField false (speed p σ l) (height U l)) (secondX U l σ) (-σ) := by
  refine ⟨fun z _ => by simp [secondX,h.ends],?_,?_⟩
  · intro t ht u hu v _ huv
    have hx := add_pos_of_nonneg_of_pos (h.nonneg t ht) (mul_pos (sq_pos_of_pos hl)
      (show 0 < u from hu))
    dsimp only [secondX]
    rw [neg_mul,neg_mul,neg_lt_neg_iff,← mul_div_assoc,← mul_div_assoc,sq_sign hσ]
    exact one_div_lt_one_div_of_lt (sqrt_pos_of_pos hx)
      (sqrt_lt_sqrt hx.le (by gcongr))
  intro a ha b hb z Z hz hp
  have hk := uIcc_subset_Icc ha hb
  exact second_solution hσ hl (fun _ ht => h.nonneg _ (hk ht))
    (fun _ ht => (h.law.2.2 _ (Icc_subset_uIcc (hk ht))).mono
      (hk.trans Icc_subset_uIcc)) hz (fun t _ => hp t)

end
end SmalePugh.Proof.Generic
end

module

public import SmalePugh.Proof.Parameters
import Mathlib.Tactic.Linarith

/-!
# Degree and rational coordinates under the symmetric time change
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof
open SmalePugh.Support
@[expose] public section


open Polynomial

def QPoly (p : Polynomial ℝ) := ∀ n : ℕ, ∃ q : ℚ, p.coeff n = q

theorem qPoly_map (p : Polynomial ℝ) :
    QPoly p ↔ ∃ f : Polynomial ℚ, f.map (algebraMap ℚ ℝ) = p := by
  constructor
  · intro h
    choose q hq using h
    refine ⟨∑ i : Fin (p.natDegree+1), C (q i) * X ^ i.val,?_⟩
    simp only [Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_pow,map_C,map_X,
      show ∀ x : ℚ, algebraMap ℚ ℝ x = (x:ℝ) from fun _ => rfl,← hq]
    exact recover_poly (le_refl p.natDegree)
  · rintro ⟨f,rfl⟩ n
    exact ⟨f.coeff n,by rw [coeff_map]; simp⟩

theorem QPoly.unit {p : Polynomial ℝ} (h : QPoly p) : QPoly (toUnit p) := by
  obtain ⟨f,rfl⟩ := (qPoly_map p).mp h
  exact (qPoly_map _).mpr ⟨2*f.comp (2*X-1),by simp [toUnit,Polynomial.map_comp]⟩

theorem qPoly_toUnit (p : Polynomial ℝ) : QPoly (toUnit p) ↔ QPoly p := by
  refine ⟨fun h => ?_,QPoly.unit⟩
  obtain ⟨f,hf⟩ := (qPoly_map _).mp h
  refine (qPoly_map _).mpr ⟨C (1/2)*f.comp (C (1/2)*(X+1)),?_⟩
  rw [Polynomial.map_mul,map_C,Polynomial.map_comp,hf,Polynomial.map_mul,Polynomial.map_add,map_X,
    Polynomial.map_one,map_C,toUnit,mul_comp,comp_assoc]
  have he : (2*X-1 : Polynomial ℝ).comp (C (algebraMap ℚ ℝ (1/2))*(X+1)) = X := by
    simp only [sub_comp,mul_comp,X_comp,ofNat_comp,one_comp]
    rw [← mul_assoc,show ((2:ℕ):Polynomial ℝ) * C (algebraMap ℚ ℝ (1/2)) = 1 by
      rw [← map_natCast C 2,← map_mul]; norm_num]
    ring
  rw [he,comp_X,ofNat_comp,← mul_assoc,← map_natCast C 2,← map_mul]
  norm_num

theorem degree_toUnit (p : Polynomial ℝ) : (toUnit p).natDegree = p.natDegree := by
  have h : (2 * X : Polynomial ℝ).natDegree = 1 := by
    rw [← map_ofNat C 2,natDegree_C_mul two_ne_zero,natDegree_X]
  rw [toUnit,← map_ofNat C 2,natDegree_C_mul two_ne_zero,natDegree_comp,
    natDegree_sub_eq_left_of_natDegree_lt (by rw [map_ofNat,h,natDegree_one]; decide),map_ofNat,h,
    mul_one]

def unitPair (p : Pair) : Pair := (toUnit p.1,toUnit p.2)

theorem unit_degree (p : Pair) (d : ℕ) : DegreeLE (unitPair p) d ↔ DegreeLE p d := by
  simp only [DegreeLE,unitPair,degree_toUnit]

theorem unit_rational (p : Pair) : RationalCubics (unitPair p) ↔ RationalCubics p := by
  simp only [RationalCubics,unitPair,degree_toUnit,forall_and]
  exact and_congr_right fun _ => and_congr_right fun _ => and_congr (qPoly_toUnit _) (qPoly_toUnit _)

end
end SmalePugh.Proof
end

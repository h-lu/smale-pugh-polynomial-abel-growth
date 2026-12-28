module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Ordered nonsingular evaluations for an independent family of functions
-/

set_option autoImplicit false
noncomputable section
open Set Module Matrix
namespace SmalePugh.Proof
@[expose] public section

theorem ordered_evaluations {n : ℕ} {I : Set ℝ} {f : Fin n → I → ℝ}
    (h : LinearIndependent ℝ f) :
    ∃ b : Fin n → I, StrictMono b ∧ ∀ y : Fin n → ℝ, ∃! a : Fin n → ℝ,
      ∀ i, (∑ j, a j * f j (b i)) = y i := by
  classical
  obtain ⟨s,_,_,hs,hi⟩ := exists_linearIndepOn_extension (linearIndepOn_empty ℝ (flip f))
    (empty_subset univ)
  have hi' : LinearIndependent ℝ (flip f ∘ ((↑) : s → I)) := hi
  have htop : ⊤ ≤ Submodule.span ℝ (range (flip f ∘ ((↑) : s → I))) := by
    rw [range_comp,Subtype.range_coe,← span_flip_eq_top_iff_linearIndependent.mpr h]
    rw [image_univ] at hs
    exact Submodule.span_le.mpr hs
  let B := Basis.mk hi' htop
  let _ := FiniteDimensional.fintypeBasisIndex B
  have he : Fintype.card s = n := by
    rw [← finrank_eq_card_basis B,finrank_pi,Fintype.card_fin]
  let e := (Fintype.equivFinOfCardEq he).symm
  let v : Fin n → I := (↑) ∘ e
  have hv : Function.Injective v := Subtype.val_injective.comp e.injective
  let σ := Tuple.sort v
  let b := v ∘ σ
  have hb : StrictMono b :=
    (Tuple.monotone_sort v).strictMono_of_injective (hv.comp σ.injective)
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun i j => f j (b i))
  have hu : IsUnit A :=
    linearIndependent_row_iff_isUnit.mp
      (hi'.comp (e ∘ σ) (e.injective.comp σ.injective))
  have hA : Function.Bijective A.mulVec :=
    ⟨mulVec_injective_iff_isUnit.mpr hu,mulVec_surjective_iff_isUnit.mpr hu⟩
  refine ⟨b,hb,fun y => ?_⟩
  have hiff (a : Fin n → ℝ) :
      (∀ i, (∑ j, a j * f j (b i)) = y i) ↔ A.mulVec a = y := by
    rw [funext_iff]
    simp only [A,mulVec,dotProduct,of_apply,mul_comm]
  simp_rw [hiff]
  exact hA.existsUnique y

end
end SmalePugh.Proof
end

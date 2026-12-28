module

public import SmalePugh.Proof.Path
public import SmalePugh.Support.Planar
public import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp

/-!
# Passage to the reciprocal coordinate

Both transformations are made only on a full interval avoiding zero.
-/

set_option autoImplicit false
noncomputable section
open Set
namespace SmalePugh.Proof
open Support Support.Planar
public section

theorem reciprocalLaw : ReciprocalLaw := by
  intro p r hr
  have hi : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  constructor
  · intro x hx
    have hs : ∀ t ∈ uIcc (0 : ℝ) 1, 0 < r * x t := fun _ ht => solves_sign hx hr ht
    have hn : ∀ t ∈ uIcc (0 : ℝ) 1, x t ≠ 0 :=
      fun t ht h => (hs t ht).ne' (by rw [h,mul_zero])
    refine ⟨hi ▸ hs, congrArg Inv.inv hx.1, hx.2.1.inv₀ hn, ?_⟩
    intro t ht
    have ht' := hn t ht
    convert (hx.2.2 t ht).inv ht' using 1
    simp only [velocity, reciprocal, show ∀ x : ℝ, algebraMap ℝ ℝ x = x from fun _ => rfl]
    field_simp
    ring
  · intro v hv hn
    rw [← hi] at hn
    refine ⟨by simp [hv.1], hv.2.1.inv₀ hn, ?_⟩
    intro t ht
    have ht' := hn t ht
    convert (hv.2.2 t ht).inv ht' using 1
    simp only [velocity, reciprocal, show ∀ x : ℝ, algebraMap ℝ ℝ x = x from fun _ => rfl]
    field_simp
    ring

end
end SmalePugh.Proof
end

module

public import SmalePugh.Proof.CrossingWeights
import Mathlib.Tactic.Linarith

/-!
# Pairwise expansion through any prescribed energy
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Fusion
open SmalePugh.Support.Growth
@[expose] public section


open Polynomial

def mode (k : ℕ) (x : Part) : RatPoly :=
  if x.1 then e k x.2 else if k = x.2 then 1 else 0

theorem across_mixed (n p : ℕ) (y : Part) :
    ∃ H : RatPoly, across (false,p) y =
      (∑ k ∈ Finset.range n, tone k * mode k (false,p) * mode k y) + t^(n+1)*H := by
  have he : across (false,p) y = tone p * mode p y := by
    rcases y with ⟨_|_,q⟩
    · by_cases h : p = q <;> simp [across, mode, h]
    · rfl
  rw [he]
  by_cases h : p < n
  · refine ⟨0, ?_⟩
    rw [Finset.sum_eq_single_of_mem p (Finset.mem_range.mpr h), mul_zero, add_zero]
    · simp [mode]
    · intro k _ hk
      simp [mode, hk]
  · refine ⟨C ((p+1 : ℕ) : ℚ) * t^(p-n) * mode p y, ?_⟩
    rw [Finset.sum_eq_zero, zero_add, tone, show p+1 = n+1+(p-n) by omega, pow_add]
    · ring
    · intro k hk
      have hkp : k ≠ p := ne_of_lt ((Finset.mem_range.mp hk).trans_le (by omega))
      simp [mode, hkp]

theorem across_full (n p q : ℕ) :
    ∃ H : RatPoly, across (true,p) (true,q) =
      (∑ k ∈ Finset.range n, tone k * mode k (true,p) * mode k (true,q)) + t^(n+1)*H := by
  obtain ⟨H,h⟩ := orthogonal n p q
  refine ⟨H, ?_⟩
  have hh := congrArg (fun a => a * t) h
  rw [add_mul, Finset.sum_mul] at hh
  rw [show across (true,p) (true,q) =
        (if p = q then ((q+1 : ℕ) : RatPoly) * t^q else 0)*t by
          by_cases he : p = q <;> simp [across, he, tone, pow_succ, mul_assoc],
      hh]
  congr 1
  · apply Finset.sum_congr rfl
    intro k _
    simp only [mode, ↓reduceIte, tone, map_natCast, pow_succ]
    ring
  · rw [pow_succ]; ring

theorem across_expand (n : ℕ) (x y : Part) :
    ∃ H : RatPoly, across x y =
      (∑ k ∈ Finset.range n, tone k * mode k x * mode k y) + t^(n+1)*H := by
  rcases x with ⟨_|_,p⟩
  · exact across_mixed n p y
  rcases y with ⟨_|_,q⟩
  · obtain ⟨H,h⟩ := across_mixed n q (true,p)
    refine ⟨H, ?_⟩
    rw [across_symm, h]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _
  exact across_full n p q

theorem across_coeff (n : ℕ) (x y : Part) (p : RatPoly) :
    (across x y * p).coeff n =
    ((∑ k ∈ Finset.range n, tone k * mode k x * mode k y) * p).coeff n := by
  obtain ⟨H,h⟩ := across_expand n x y
  rw [h, add_mul, mul_assoc (t^_), coeff_add, t, coeff_X_pow_mul', ite_eq_right (by omega), add_zero]

end
end SmalePugh.Proof.Fusion
end

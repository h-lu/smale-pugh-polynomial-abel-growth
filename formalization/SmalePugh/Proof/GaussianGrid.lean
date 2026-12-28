module

public import SmalePugh.Proof.GaussianTable
import Mathlib.Tactic.Linarith

/-!
# Exact formula with a short outer sum for the remaining high digits
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Fusion
open SmalePugh.Support.Growth
@[expose] public section


open Finset Real

def edges (g : ℕ) := g*(g*2)
def budget (g w : ℕ) := edges g * partWeight g w

theorem edge_count (g : ℕ) :
    Fintype.card (Edge (Fin g) Bool) = edges g := by
  simp [edges]

theorem energy_digits (g w : ℕ) : energy (digitsCost g w) = budget g w := by
  unfold energy
  simp [digitsCost, budget, edges]

theorem block_size_eq {n u w g : ℕ} (h : n = u+w*(g*g)) :
    2^n = 2^u * ((2^w)^g)^g := by rw [h, pow_add, pow_mul, pow_mul]

theorem split_gaussian {n u w g : ℕ} (h : n = u+w*(g*g)) :
    gaussian n = ∑ i : Fin (2^u), ∑ j : Fin (((2^w)^g)^g),
      contribute (j.val + ((2^w)^g)^g * i.val) := by
  change ∑ a ∈ range (2^n), contribute a = _
  rw [block_size_eq h, ← Fin.sum_univ_eq_sum_range,
    ← (finProdFinEquiv (m := 2^u) (n := ((2^w)^g)^g)).sum_comp (fun i => contribute i.val), Fintype.sum_prod_type]
  rfl

theorem gaussian_grid {l n u w g : ℕ} (hg : g = width l) (h : n = u+w*(g*g)) :
    ∃ t, WellFormed t ∧ Formula n t (gaussian n) ∧ R t = g ∧
    log (S t) ≤ (u:ℝ)*log 2 + g*(w*log 2) + price l (edges g) (budget g w) := by
  have : NeZero g := ⟨(hg ▸ (width_pos l)).ne'⟩
  have hs : WellFormed [((2^w)^g,1)] :=
    well_cons (by apply Nat.one_le_pow; positivity) ⟨0,rfl⟩ (by intro a ha; simp at ha)
  obtain ⟨t,ht,hR,hS,hf⟩ := grid_formula l n (budget g w) (Fin g) Bool
    (by simp [hg]) (by simp) _ hs
  obtain ⟨J,hJ⟩ := interpolation_exists g ((2^w)^g)
  have hu : 1 ≤ 2^u := by apply Nat.one_le_pow; decide
  refine ⟨(2^u,1)::t, well_cons hu ⟨0,rfl⟩ ht, ?_, ?_, ?_⟩
  · apply layer_sum (I := Fin (2^u)) (by simp)
      (fun i => gridValue (digitsCost g w) (digitTable w (((2^w)^g)^g * i.val) J))
    · intro i
      apply hf _ (energy_digits _ _).le
      apply digitTable_layer
      rw [block_size_eq h, mul_comm (2^u), add_comm, ← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ i.isLt
    · rw [split_gaussian h]
      exact sum_congr rfl fun i _ => (digitTable_eval _ hJ).symm
  · change 1 * R t = _
    rw [hR]
    simp [R]
  rw [log_cons hu ht, Nat.cast_pow, log_pow]
  rw [edge_count, show S [((2^w)^g,1)] = (2^w)^g by simp [S], Nat.cast_pow, Nat.cast_pow,
    log_pow, log_pow] at hS
  push_cast at hS ⊢
  linarith

end
end SmalePugh.Proof.Fusion
end

module

public import SmalePugh.Proof.CubeParity
import Mathlib.Tactic.Linarith

/-!
# A cubical mesh for the maximum norm in any finite dimension
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Cube
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Metric

abbrev Vec (ι : Type) := ι → ℝ

def mesh {ι : Type} (p : Vec ι) (r : ℝ) (N : ℕ) (x : Grid ι) : Vec ι :=
  fun i => p i - r + (2*r/N) * (min (x i) N : ℕ)

variable {ι : Type} {N : ℕ} {p : Vec ι} {r : ℝ}

theorem mesh_lo (p : Vec ι) (r : ℝ) {i : ι} {x : Grid ι} (hx : x i = 0) :
    mesh p r N x i = p i - r := by simp [mesh,hx]

theorem mesh_hi (p : Vec ι) (r : ℝ) {i : ι} {x : Grid ι} (hN : 0 < N) (hx : x i = N) :
    mesh p r N x i = p i + r := by
  rw [mesh,hx,min_self,div_mul_cancel₀ _ (by positivity)]
  ring

variable [Fintype ι]

theorem mesh_mem (p : Vec ι) (x : Grid ι) (hr : 0 < r) (hN : 0 < N) :
    mesh p r N x ∈ closedBall p r := by
  rw [mem_closedBall,dist_pi_le_iff hr.le]
  intro i
  rw [Real.dist_eq,abs_le,mesh]
  have hu : (2*r/N)*(min (x i) N : ℕ) ≤ 2*r :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (min_le_right _ _)) (by positivity :
      0 ≤ 2*r/N)).trans_eq (div_mul_cancel₀ _ (by positivity))
  constructor <;> linarith [show 0 ≤ (2*r/N)*(min (x i) N : ℕ) by positivity]

theorem mesh_near (p : Vec ι) {x y : Grid ι} (hr : 0 < r) (N : ℕ)
    (h : Vertex Finset.univ x y) : dist (mesh p r N x) (mesh p r N y) ≤ 2*r/N := by
  rw [dist_pi_le_iff (by positivity)]
  intro i
  rw [Real.dist_eq,abs_le,mesh,mesh]
  have h₁ : min (x i) N ≤ min (y i) N := by have := h i; omega
  have h₂ : min (y i) N ≤ min (x i) N + 1 := by have := h i; omega
  have h₃ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h₁) (by positivity : 0 ≤ 2*r/N)
  have h₄ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h₂) (by positivity : 0 ≤ 2*r/N)
  rw [Nat.cast_add,Nat.cast_one] at h₄
  constructor <;> linarith [show 0 ≤ 2*r/N by positivity]

theorem small_mesh {ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ 2*r/N < ε := by
  obtain ⟨N,hN⟩ := exists_nat_gt (2*r/ε)
  have hp : 0 < (N:ℝ) := (by positivity : 0 < 2*r/ε).trans hN
  exact ⟨N,by exact_mod_cast hp,(div_lt_iff₀ hp).mpr (by linarith [(div_lt_iff₀ hε).mp hN])⟩

end
end SmalePugh.Proof.Cube
end

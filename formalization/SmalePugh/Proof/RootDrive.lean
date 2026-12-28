module

public import SmalePugh.Proof.AnchoredShot
import Mathlib.Tactic.Linarith

/-!
# A regularized equation for the correction to a squared reciprocal
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Gaps
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Scalar Real Polynomial
open scoped NNReal

def floorRoot (τ u : ℝ) := √(max u (τ^2))

variable {τ δ h u v w : ℝ}

theorem floor_low (τ u : ℝ) : |τ| ≤ floorRoot τ u := by
  rw [← sqrt_sq_eq_abs]
  exact sqrt_le_sqrt (le_max_right _ _)

theorem floor_nonneg (τ u : ℝ) : 0 ≤ floorRoot τ u :=
  (abs_nonneg _).trans (floor_low _ _)

theorem floor_eq (hu : τ^2 ≤ u) : floorRoot τ u = √u := by
  rw [floorRoot,max_eq_left hu]

theorem floor_sq (τ u : ℝ) : floorRoot τ u ^ 2 = max u (τ^2) :=
  sq_sqrt ((sq_nonneg _).trans (le_max_right _ _))

theorem floor_div (hw : 0 < w) (τ u : ℝ) :
    floorRoot τ u / w = floorRoot (τ/w) (u/w^2) := by
  apply (sq_eq_sq₀ (div_nonneg (floor_nonneg _ _) hw.le) (floor_nonneg _ _)).mp
  rw [div_pow,floor_sq,floor_sq,div_pow,max_div_div_right (sq_nonneg _)]

theorem floor_error (τ u v : ℝ) :
    |floorRoot τ u - floorRoot τ v| * floorRoot τ v ≤ |u-v| := by
  have h : 0 ≤ floorRoot τ u + floorRoot τ v :=
    add_nonneg (floor_nonneg _ _) (floor_nonneg _ _)
  calc
    _ ≤ |floorRoot τ u - floorRoot τ v| * |floorRoot τ u + floorRoot τ v| := by
      rw [abs_of_nonneg h]
      gcongr
      exact le_add_of_nonneg_left (floor_nonneg _ _)
    _ ≤ |u-v| := by
      rw [← abs_mul,mul_comm,← sq_sub_sq,floor_sq,floor_sq]
      exact abs_max_sub_max_le_abs _ _ _

theorem floor_slope (hτ : 0 < τ) (u v : ℝ) :
    |floorRoot τ u-floorRoot τ v| ≤ τ⁻¹ * |u-v| := by
  rw [inv_mul_eq_div,le_div_iff₀ hτ]
  exact (mul_le_mul_of_nonneg_left ((le_abs_self τ).trans (floor_low τ v)) (abs_nonneg _)).trans
    (floor_error _ _ _)

structure Drive where
  F : Polynomial ℝ
  A : Polynomial ℝ
  B : Polynomial ℝ

namespace Drive

def rhs (d : Drive) (h τ t y : ℝ) :=
  d.A.eval t + d.B.eval t * floorRoot τ (d.F.eval t + 2*h*y)

def field (d : Drive) (δ h τ : ℝ) := clamped (fun _ => 0) δ⁻¹ (d.rhs h τ)

def Y (d : Drive) (δ h τ c r : ℝ) := shot (d.field δ h τ) c r

def U (d : Drive) (h : ℝ) (y : ℝ → ℝ) (t : ℝ) := d.F.eval t + 2*h*y t

theorem rhs_cont (d : Drive) (h τ : ℝ) : Continuous (Function.uncurry (d.rhs h τ)) := by
  unfold Function.uncurry rhs floorRoot
  fun_prop

theorem regular (d : Drive) (h : ℝ) (hτ : 0 < τ) {S : Set (ℝ × ℝ)} (hS : IsCompact S) :
    RegularOn (d.rhs h τ) S := by
  have hr : RegularOn (fun t y => floorRoot τ (d.F.eval t + 2*h*y)) S := by
    refine ⟨?_,⟨τ⁻¹ * |2*h|,by positivity⟩,fun t u v _ _ => ?_⟩
    · apply Continuous.continuousOn
      unfold Function.uncurry floorRoot
      fun_prop
    simp only [Real.dist_eq]
    refine (floor_slope hτ _ _).trans ?_
    rw [add_sub_add_left_eq_sub,← mul_sub,abs_mul,← mul_assoc]; exact le_rfl
  exact (regular_const d.A.continuous).add (hr.weight hS d.B.continuous)

theorem ok (d : Drive) (h : ℝ) (hδ : 0 < δ) (hτ : 0 < τ) : FieldOK (d.field δ h τ) := by
  have hc := (isCompact_Icc (a := (0:ℝ)) (b := 1)).prod (isCompact_closedBall (0:ℝ) δ⁻¹)
  exact (d.regular h hτ hc).clamp hc (continuousOn_const (c := 0))
    (inv_nonneg.mpr hδ.le) (fun _ ht _ hu => ⟨ht,hu⟩)

theorem based (d : Drive) (h : ℝ) (hδ : 0 < δ) (hτ : 0 < τ) {c : ℝ}
    (hc : c ∈ unitSeg) (r : ℝ) : Based (d.field δ h τ) c r (d.Y δ h τ c r) :=
  (d.ok h hδ hτ).shot hc r

end Drive

end
end SmalePugh.Proof.Gaps
end

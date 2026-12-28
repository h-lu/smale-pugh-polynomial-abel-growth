module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Normed.Module.Multilinear.Curry
import Mathlib.Tactic.Linarith

/-!
# A power series for division by the last scalar coordinate
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Secant
@[expose] public section

open scoped NNReal ENNReal
variable {K E F : Type} [NontriviallyNormedField K]
  [NormedAddCommGroup E] [NormedSpace K E] [NormedAddCommGroup F] [NormedSpace K F]
  {n : ℕ}

def reset : (E × K) →L[K] (E × K) := (ContinuousLinearMap.fst K E K).prod 0

def select (i : Fin (n+1)) (j : Fin n) : (E × K) →L[K] (E × K) :=
  if i.succAbove j < i then .id K _ else reset

def term (p : FormalMultilinearSeries K (E × K) F) (i : Fin (n+1)) :
    (E × K) [×n]→L[K] F :=
  (((p (n+1)).curryMid i) (0,1)).compContinuousLinearMap (select i)

def series (p : FormalMultilinearSeries K (E × K) F) : FormalMultilinearSeries K (E × K) F :=
  fun n => ∑ i : Fin (n+1), term p i

theorem select_bound (i : Fin (n+1)) (j : Fin n) : ‖select (K := K) (E := E) i j‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  unfold select
  split
  · simp
  · change ‖(x.1,(0:K))‖ ≤ 1 * ‖x‖
    simp [Prod.norm_def]

theorem term_bound (p : FormalMultilinearSeries K (E × K) F) (i : Fin (n+1)) :
    ‖term p i‖ ≤ ‖p (n+1)‖ := by
  have h : ∏ j, ‖select (K := K) (E := E) i j‖ ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => select_bound i j)
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) h).trans ?_)
  refine (((p (n+1)).curryMid i).le_opNorm (0,1)).trans ?_
  simp [ContinuousMultilinearMap.norm_curryMid,Prod.norm_def]

theorem series_bound (p : FormalMultilinearSeries K (E × K) F) (n : ℕ) :
    ‖series p n‖ ≤ 2^n * ‖p (n+1)‖ := by
  apply (norm_sum_le _ _).trans
  refine (Finset.sum_le_card_nsmul _ _ _ (fun i _ => term_bound p i)).trans ?_
  rw [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.lt_two_pow_self (n := n))) (norm_nonneg _)

theorem positive_radius {p : FormalMultilinearSeries K (E × K) F} (h : 0 < p.radius) :
    0 < (series p).radius := by
  obtain ⟨r,hr,hr'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h
  have hr₀ : 0 < r := by exact_mod_cast hr
  refine lt_of_lt_of_le (show 0 < (↑(r/2) : ℝ≥0∞) by positivity)
    ((series p).le_radius_of_summable ?_)
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    (p.shift.summable_norm_mul_pow (by rw [p.radius_shift]; exact hr'))
  rw [FormalMultilinearSeries.shift,ContinuousMultilinearMap.curryRight_norm]
  simp only [NNReal.coe_div,NNReal.coe_ofNat]
  refine (mul_le_mul_of_nonneg_right (series_bound p n) (by positivity : 0 ≤ ((r:ℝ)/2)^n)).trans ?_
  rw [div_pow]
  apply le_of_eq
  field_simp

end
end SmalePugh.Proof.Secant
end

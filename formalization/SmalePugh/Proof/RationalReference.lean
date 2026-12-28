module

public import SmalePugh.Proof.ConstrainedVariation
public import SmalePugh.Proof.AnalyticPaths
import Mathlib.Tactic.Linarith

/-!
# The positive rational trajectory and its multiplier
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Generic
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Real Polynomial MeasureTheory

def base (P : Polynomial ℝ) := (P.eval 0)⁻¹

variable {g P : Polynomial ℝ} {t : ℝ}

theorem positive_at (hp : PositiveLoop P) (ht : t ∈ uIcc (0:ℝ) 1) : 0 < P.eval t :=
  hp.2 _ ((uIcc_of_le (zero_le_one : (0:ℝ) ≤ 1)) ▸ ht)

theorem base_pos (hp : PositiveLoop P) : 0 < base P :=
  inv_pos.mpr (positive_at hp left_mem_uIcc)

theorem reference_solution (g : Polynomial ℝ) (hp : PositiveLoop P) :
    Solves (RationalPair g P) 0 1 (base P) (fun t => (P.eval t)⁻¹) := by
  refine ⟨rfl,P.continuous.continuousOn.inv₀ (fun _ ht => (positive_at hp ht).ne'),?_⟩
  intro t ht
  have ht' := positive_at hp ht
  have hd := (P.hasDerivAt t).inv ht'.ne'
  convert hd.hasDerivWithinAt using 1
  simp [SmalePugh.velocity,RationalPair]
  field_simp
  ring

theorem reference_path (g : Polynomial ℝ) (hp : PositiveLoop P) (ht : t ∈ uIcc (0:ℝ) 1) :
    path (RationalPair g P) 0 (base P) t = (P.eval t)⁻¹ :=
  (eq_path (reference_solution g hp) ht).symm

theorem reference_closed (g : Polynomial ℝ) (hp : PositiveLoop P) :
    base P ∈ closed (RationalPair g P) 0 :=
  ⟨⟨_,reference_solution g hp⟩,by rw [ret,reference_path g hp right_mem_uIcc,base,hp.1]⟩

theorem reference_graph (g : Polynomial ℝ) (hp : PositiveLoop P) :
    RationalGraph (RationalPair g P) (base P) :=
  ⟨reference_closed g hp,1,P,fun t ht => ⟨(hp.2 t ht).ne',by
    rw [reference_path g hp (Icc_subset_uIcc ht),eval_one,one_div]⟩⟩

theorem div_integrable (g : Polynomial ℝ) (hp : PositiveLoop P) :
    IntervalIntegrable (fun t => g.eval t / P.eval t) volume 0 1 :=
  (g.continuous.continuousOn.div P.continuous.continuousOn
    (fun _ ht => (positive_at hp ht).ne')).intervalIntegrable

theorem reference_multiplier (g : Polynomial ℝ) (hp : PositiveLoop P) :
    HasDerivAt (ret (RationalPair g P) 0) (exp (-test g P)) (base P) := by
  have hd : (∫ t in (0:ℝ)..1, P.derivative.eval t/P.eval t) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => log (P.eval t))
      (fun t ht => (P.hasDerivAt t).log (positive_at hp ht).ne') (div_integrable _ hp),hp.1,
      sub_self]
  have ht := ret_derivative (reference_closed g hp).1
  rw [← exp_eq_exp_ℝ] at ht
  convert ht using 2
  have he : -test g P = ∫ t in (0:ℝ)..1, -3 * (P.derivative.eval t/P.eval t) - g.eval t/P.eval t := by
    rw [intervalIntegral.integral_sub ((div_integrable _ hp).const_mul _) (div_integrable _ hp),
      intervalIntegral.integral_const_mul,hd,mul_zero,zero_sub]
    rfl
  rw [he]
  apply intervalIntegral.integral_congr
  intro t ht'
  have h₁ := positive_at hp ht'
  dsimp only
  rw [reference_path g hp ht']
  simp [RationalPair]
  field_simp
  ring

theorem graph_hyperbolic (hp : PositiveLoop P) (ht : test g P ≠ 0) :
    base P ∈ branch (RationalPair g P) 1 := by
  refine ⟨by rw [one_mul]; exact base_pos hp,reference_closed g hp,_,
    fun h => ht ?_,reference_multiplier g hp⟩
  exact neg_eq_zero.mp (Real.exp_injective (h.trans Real.exp_zero.symm))

end
end SmalePugh.Proof.Generic
end

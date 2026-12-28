module

public import SmalePugh.Proof.RootMass
import Mathlib.Tactic.Linarith

/-!
# Real root mass at and away from the isolated origin
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

variable {p : Pair}

theorem D_analytic (p : Pair) : AnalyticOnNhd ℝ (D p) (realDomain p) :=
  fun _ h => analytic_deflated h

theorem mass_split (p : Pair) :
    mass p = analyticOrderAt (D p) 0 + nonzeroMass p := by
  rw [mass,zeros_split _ (singleton_subset_iff.mpr (show (0:ℝ) ∈ realDomain p from zero_mem _ _)),
    zeros_single]
  rfl

theorem nonzero_isolated (hp : ¬ Center p (-1)) :
    isolated p (-1) \ {0} = {x ∈ {x ∈ realDomain p | x ≠ 0} | D p x = 0} := by
  rw [noncenter_isolated hp]
  ext r
  by_cases hr : r = 0
  · simp [hr]
  simp only [Set.mem_sdiff,mem_singleton_iff,closed_deflated hr,mem_ofPred_eq,hr,ne_eq,not_false_eq_true,
    and_true]
  rfl

theorem realCounts : RealCounts := by
  classical
  intro p hp
  have hc : count p (-1) = signed p (-1) 1 + signed p (-1) (-1) + 1 := by
    rw [count_decomposition,ite_eq_right hp]
  have he := (nonzero_count p (-1)).symm.trans (congrArg Set.encard (nonzero_isolated hp))
  have hu : signed p (-1) 1 + signed p (-1) (-1) ≤ nonzeroMass p :=
    he.trans_le (encard_le_zeros (fun x hx => D_analytic p x hx.1))
  refine ⟨mass_split p,hu,hc,?_,fun hs => ?_⟩
  · rw [hc,mass_split]
    exact add_le_add_left (hu.trans le_add_self) _
  rw [hc,he,nonzeroMass,zeros_eq_encard]
  intro r hr he
  exact ((hyperbolic_iff_order hr.2).mp (hs r ⟨hr.1,he⟩ hr.2)).2

theorem noncenter_of_finite_mass (h : mass p < ⊤) : ¬ Center p (-1) := by
  intro hc
  have he : analyticOrderAt (D p) 0 = ⊤ := by
    have hu : analyticOrderAt (displacement p (-1) : ℝ → ℝ) 0 = ⊤ :=
      analyticOrderAt_eq_top.mpr (show ∀ᶠ r in 𝓝 (0:ℝ), displacement p (-1) r = 0 from
        (eventually_mem_set.mpr hc).mono fun _ hr => sub_eq_zero.mpr hr.2)
    rw [displacement_order (zero_mem _ _),ite_eq_left rfl] at hu
    simpa [D] using hu
  rw [mass_split,he,top_add] at h
  exact lt_irrefl _ h

end
end SmalePugh.Proof
end

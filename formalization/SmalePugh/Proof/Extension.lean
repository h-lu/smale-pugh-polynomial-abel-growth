module

public import SmalePugh.Proof.Reality
import Mathlib.Tactic.Linarith

/-!
# Compatibility and mass on the union of a disc and the full real domain
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section


variable {p : Pair} {ρ : ℝ} {z : ℂ}

theorem mem_disc : z ∈ disc ρ ↔ ‖z‖ ≤ ρ := by simp [disc]

theorem real_disc {r : ℝ} : (r : ℂ) ∈ disc ρ ↔ |r| ≤ ρ := by
  rw [mem_disc,Complex.norm_real,Real.norm_eq_abs]

theorem actual_extension (h : disc ρ ⊆ domain p (-1)) : Extension p ρ := by
  have h₁ : joined p ρ ⊆ domain p (-1) :=
    union_subset h (image_subset_iff.mpr fun _ hr => real_iff.mpr hr)
  exact ⟨h₁,fun _ hz => analytic_ret (h₁ hz),fun _ hz => analytic_deflated (h₁ hz),
    D_analytic p,fun _ hr => ⟨DC_real hr,order_real hr⟩⟩

theorem extension_exists (p : Pair) : ∃ ρ : ℝ, 0 < ρ ∧ Extension p ρ := by
  obtain ⟨ρ,hρ,h⟩ := (Metric.nhds_basis_closedBall (x := (0:ℂ))).mem_iff.mp
    ((return_open p (-1)).mem_nhds (zero_mem _ _))
  exact ⟨ρ,hρ,actual_extension h⟩

theorem extension_disc (h : Extension p ρ) : disc ρ ⊆ domain p (-1) :=
  subset_union_left.trans h.1

theorem extension_mono {r : ℝ} (hr : r ≤ ρ) (h : Extension p ρ) : Extension p r :=
  actual_extension ((Metric.closedBall_subset_closedBall hr).trans (extension_disc h))

theorem extension_mass (p : Pair) (ρ : ℝ) :
    zeros (DC p) (joined p ρ) = zeros (DC p) (disc ρ) +
      zeros (D p) {r ∈ realDomain p | ρ < |r|} := by
  have he : joined p ρ \ disc ρ =
      Complex.ofReal '' {r ∈ realDomain p | ρ < |r|} := by
    ext z
    constructor
    · rintro ⟨h|⟨r,hr,rfl⟩,hn⟩
      · exact (hn h).elim
      exact ⟨r,⟨hr,lt_of_not_ge (mt real_disc.mpr hn)⟩,rfl⟩
    · rintro ⟨r,hr,rfl⟩
      exact ⟨Or.inr ⟨r,hr.1,rfl⟩,mt real_disc.mp (not_le.mpr hr.2)⟩
  rw [zeros_split _ (show disc ρ ⊆ joined p ρ from subset_union_left),he,
    zeros_image (S := {r ∈ realDomain p | ρ < |r|}) (f := D p) Complex.ofReal_injective.injOn (fun _ hr => order_real hr.1)]

theorem path_compatibility (p : Pair) (a r : ℝ) (hr : r ∈ domain p a)
    {t : ℝ} (ht : t ∈ uIcc a 1) :
    path p a (r : ℂ) t = ((path p a r t : ℝ) : ℂ) :=
  (eq_path (solves_complex (path_solves hr)) ht).symm

end
end SmalePugh.Proof
end

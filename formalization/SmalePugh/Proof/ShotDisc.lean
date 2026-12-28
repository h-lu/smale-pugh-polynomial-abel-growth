module

public import SmalePugh.Proof.InverseTube
import Mathlib.Tactic.Linarith

/-!
# A common domain for both return maps over bounded cubic families
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section


theorem vec_pair (v : Cubics) : vec (pair v) = v :=
  Prod.ext (funext (poly_entry v.1)) (funext (poly_entry v.2))

theorem degree_pair (v : Cubics) : DegreeLE (pair v) 3 := ⟨degree_poly v.1,degree_poly v.2⟩

theorem pair_vec {p : Pair} (h : DegreeLE p 3) : pair (vec p) = p :=
  Prod.ext (recover_poly h.1) (recover_poly h.2)

theorem normalized_vec {p : Pair} (h : DegreeLE p 3) (hn : Normalized p) : ‖vec p‖ ≤ 1 := by
  have he : scale (dataPair (d := 3) (vec p)) = 1 := (congrArg scale (pair_vec h)).trans hn
  rw [scale_chart] at he
  obtain ⟨ha,hb⟩ := max_le_iff.mp he.le
  rw [Prod.norm_def,max_le_iff]
  exact ⟨by nlinarith [Real.sq_sqrt (norm_nonneg (vec p).1),Real.sqrt_nonneg ‖(vec p).1‖],hb⟩

def ShotDisc (p : Pair) (ρ : ℝ) : Prop :=
  Extension p ρ ∧ ∀ t ∈ Icc (-1:ℝ) 1, ∀ z ∈ disc ρ, (backward p t z).Nonempty

theorem uniform_shots (K : ℝ) : ∃ ρ : ℝ, 0 < ρ ∧
    ∀ p : Pair, DegreeLE p 3 → ‖vec p‖ ≤ K → ShotDisc p ρ := by
  let S := Metric.closedBall (0:Cubics) K
  have hS : IsCompact S := isCompact_closedBall _ _
  have hF : ∀ᶠ z in 𝓝 (0:ℂ), ∀ v ∈ S, z ∈ domain (pair v) (-1) := by
    apply compact_uniform hS
    intro v _
    exact (continuous_swap.tendsto ((0:ℂ),v)).eventually
      (joint_direct (v := (v,0)) (zero_mem _ _)).2
  have hB : ∀ᶠ z in 𝓝 (0:ℂ), ∀ u ∈ S ×ˢ Icc (-1:ℝ) 1,
      (backward (pair u.1) u.2 z).Nonempty :=
    compact_uniform (hS.prod isCompact_Icc) (fun u hu => near_backward u.1 hu.2)
  obtain ⟨ρ,hρ,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hF.and hB)
  refine ⟨ρ,hρ,fun p hp hk => ?_⟩
  have hv : vec p ∈ S := by simpa [S] using hk
  have he : ShotDisc (pair (vec p)) ρ :=
    ⟨actual_extension (fun _ hz => (h hz).1 _ hv),
      fun t ht _ hz => (h hz).2 (vec p,t) ⟨hv,ht⟩⟩
  rwa [pair_vec hp] at he

namespace ShotDisc
variable {p : Pair} {ρ r : ℝ} {z : ℂ}

theorem forward (h : ShotDisc p ρ) (hz : z ∈ disc ρ) : z ∈ domain p (-1) :=
  extension_disc h.1 hz

theorem reverse (h : ShotDisc p ρ) (hz : z ∈ disc ρ) : (backward p 1 z).Nonempty :=
  h.2 1 ⟨by norm_num,le_rfl⟩ z hz

theorem analytic (h : ShotDisc p ρ) : AnalyticOnNhd ℂ (I p) (disc ρ) :=
  fun _ hz => analytic_I (h.reverse hz)

theorem mono (h : ShotDisc p ρ) (hr : r ≤ ρ) : ShotDisc p r :=
  ⟨extension_mono hr h.1,fun t ht _ hz => h.2 t ht _ (Metric.closedBall_subset_closedBall hr hz)⟩

theorem mass_eq (h : ShotDisc p ρ) : zeros (I p) (disc ρ) = zeros (DC p) (disc ρ) :=
  inverse_mass (extension_disc h.1) (fun _ hz => h.reverse hz)

end ShotDisc

end
end SmalePugh.Proof
end

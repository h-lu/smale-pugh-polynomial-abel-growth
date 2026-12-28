module

public import SmalePugh.Proof.MatchAlternative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# Uniformity in the full eight-dimensional coefficient space
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Match
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open scoped unitInterval ContDiff
open Polynomial


open Cub Metric

def rays : Set Dir := sphere 0 1 ∩ {v | 0 ≤ v.2 0}

theorem rays_compact : IsCompact rays :=
  (isCompact_sphere _ _).inter_right (isClosed_le continuous_const (by fun_prop))

theorem ray_nonzero {v : Dir} (hv : v ∈ rays) : v ≠ 0 := by
  intro e
  have h := hv.1
  simp [e] at h

def signedNorm (u : Dir) := if 0 ≤ u.2 0 then ‖u‖ else -‖u‖

theorem signed_abs (u : Dir) : |signedNorm u| = ‖u‖ := by
  unfold signedNorm
  split <;> simp

theorem signed_continuous : ContinuousAt signedNorm 0 := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨ε,hε,fun u hu => ?_⟩
  rw [show signedNorm 0 = 0 by simp [signedNorm],dist_zero_right,Real.norm_eq_abs,signed_abs]
  rwa [dist_zero_right] at hu

theorem direction (u : Dir) (hu : u ≠ 0) :
    signedNorm u ≠ 0 ∧ ∃ v ∈ rays, signedNorm u • v = u := by
  have hn : signedNorm u ≠ 0 := abs_pos.mp ((norm_pos_iff.mpr hu).trans_eq (signed_abs u).symm)
  refine ⟨hn,(signedNorm u)⁻¹ • u,⟨?_,?_⟩,smul_inv_smul₀ hn u⟩
  · rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_eq_abs,abs_inv,signed_abs,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
  · change 0 ≤ (signedNorm u)⁻¹ * u.2 0
    rw [signedNorm]
    split
    · exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (by assumption)
    · exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr (neg_nonpos.mpr (norm_nonneg _)))
        (le_of_not_ge (by assumption))

def vector (x : Adapt) : Dir := (x 6,![x 7,x 5,x 4])

theorem vector_continuous : Continuous vector := by
  apply Continuous.prodMk (by fun_prop)
  rw [continuous_pi_iff]
  intro i; fin_cases i <;> exact continuous_apply _

theorem recover {x : Adapt} {v : Dir} {d : ℝ} (he : d • v = vector x) :
    pair (coords ((x,v),d)) = x.pair := by
  have h₀ : d*v.1 = x 6 := congrArg Prod.fst he
  have h₁ : d*v.2 0 = x 7 := congrArg (fun z => z.2 0) he
  have h₂ : d*v.2 1 = x 5 := congrArg (fun z => z.2 1) he
  have h₃ : d*v.2 2 = x 4 := congrArg (fun z => z.2 2) he
  rw [coords_pair]
  simp only [lift,h₀,h₁,h₂,h₃,Weight.insert4_self]

theorem vector_nonzero {x : Adapt} (hx : ¬Center x.pair (-1)) : vector x ≠ 0 := by
  intro e
  have h : (0:ℝ) • (0:Dir) = vector x := by simp [e]
  have hc := coords_center (x,0)
  rw [recover h] at hc
  exact hx hc

variable {r₀ : ℝ}

theorem adapted_alternative (hr : 0 < r₀) :
    ∀ᶠ x in 𝓝 origin, ¬Center x.pair (-1) → Alternative x.pair r₀ := by
  have h : ∀ᶠ z in 𝓝 (origin,(0:ℝ)), ∀ v ∈ rays, z.2 ≠ 0 →
      ¬Center (pair (coords ((z.1,v),z.2))) (-1) →
        Alternative (pair (coords ((z.1,v),z.2))) r₀ := by
    apply compact_uniform rays_compact
    intro v hv
    have hj : Continuous (fun w : (Adapt × ℝ) × Dir => ((w.1.1,w.2),w.1.2)) := by fun_prop
    exact (hj.tendsto ((origin,0),v)).eventually (alternative_direction hr (ray_nonzero hv) hv.2)
  have ht : Tendsto (fun x => (x,signedNorm (vector x))) (𝓝 origin) (𝓝 (origin,0)) := by
    have hz : vector origin = 0 := by
      refine Prod.ext ?_ ?_ <;> try rfl
      funext i; fin_cases i <;> rfl
    have hc := signed_continuous.tendsto
    rw [show signedNorm 0 = 0 by simp [signedNorm]] at hc
    exact tendsto_id.prodMk_nhds (hc.comp (by simpa only [hz] using vector_continuous.tendsto origin))
  filter_upwards [ht.eventually h] with x hx hn
  obtain ⟨hd,v,hv,he⟩ := direction _ (vector_nonzero hn)
  have hp := hx v hv hd
  rw [recover he] at hp
  exact hp hn

theorem full_alternative (hr : 0 < r₀) :
    ∀ᶠ q in 𝓝 base, ¬Center (pair q) (-1) → Alternative (pair q) r₀ := by
  have ht := (adapted_analytic (v := base) (by norm_num [base,first])).continuousAt.tendsto
  rw [adapted_origin] at ht
  filter_upwards [near_origin,ht.eventually (adapted_alternative hr)] with q hq h
  rwa [hq] at h

end
end SmalePugh.Proof.Match
end

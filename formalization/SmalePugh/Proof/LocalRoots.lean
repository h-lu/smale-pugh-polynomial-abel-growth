module

public import SmalePugh.Proof.FiniteCover
public import SmalePugh.Proof.StableDisc
import Mathlib.Tactic.Linarith

/-!
# Transferring complex bounds to real analytic neighborhoods
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section


open Metric
variable {f : ℝ → ℝ} {F : ℂ → ℂ} {y : ℝ} {R ρ : ℝ}

theorem translated_isometry (y : ℝ) : Isometry (fun x : ℝ => ((x-y : ℝ) : ℂ)) := by
  apply Isometry.of_dist_eq
  intro x z
  rw [Complex.isometry_ofReal.dist_eq,dist_eq_norm,sub_sub_sub_cancel_right,dist_eq_norm]

theorem translated_order (hF : AnalyticOnNhd ℂ F (disc R))
    (he : ∀ t : ℝ, |t| ≤ R → F t = (f (y+t) : ℂ)) {x : ℝ} (hx : dist x y < R) :
    AnalyticAt ℝ f x ∧ analyticOrderAt F ((x-y : ℝ) : ℂ) = analyticOrderAt f x := by
  have h (s : ℝ) (hs : dist s y < R) : F ((s-y : ℝ) : ℂ) = (f s : ℂ) := by
    rw [he,add_sub_cancel]
    exact (Real.dist_eq s y) ▸ hs.le
  have ha := hF _ (real_disc.mpr (show |x-y| ≤ R from (Real.dist_eq x y) ▸ hx.le))
  have hb : AnalyticAt ℝ (fun z : ℝ => ((z-y : ℝ) : ℂ)) x :=
    (Complex.ofRealCLM.analyticAt _).comp (analyticAt_id.sub analyticAt_const)
  have hf : AnalyticAt ℝ f x := by
    apply ((Complex.reCLM.analyticAt _).comp (ha.restrictScalars.comp (f := fun z : ℝ => ((z-y : ℝ) : ℂ)) hb)).congr
    filter_upwards [isOpen_ball.eventually_mem hx] with s hs
    exact (congrArg Complex.re (h s hs)).trans (Complex.ofReal_re _)
  refine ⟨hf,order_isometry (translated_isometry y) hf ha ?_⟩
  filter_upwards [isOpen_ball.eventually_mem hx] with s hs
  rw [h s hs,Complex.norm_real]

theorem translated_mass (hF : AnalyticOnNhd ℂ F (disc R))
    (he : ∀ t : ℝ, |t| ≤ R → F t = (f (y+t) : ℂ)) (hρ : ρ < R) :
    AnalyticOnNhd ℝ f (closedBall y ρ) ∧
    zeros f (closedBall y ρ) ≤ zeros F (disc ρ) := by
  have ht (x : ℝ) (hx : x ∈ closedBall y ρ) := translated_order hF he ((mem_closedBall.mp hx).trans_lt hρ)
  refine ⟨fun x hx => (ht x hx).1,?_⟩
  rw [← zeros_image (g := F) (translated_isometry y).injective.injOn (fun x hx => (ht x hx).2)]
  exact zeros_mono _ (image_subset_iff.mpr fun x hx => real_disc.mpr
    ((Real.dist_eq x y) ▸ mem_closedBall.mp hx))

theorem local_control {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {F : ℕ → ℂ → ℂ} {G : ℂ → ℂ}
    (hl : LimitOn R F G)
    (hg : ∀ t : ℝ, |t| ≤ R → G t = (g (y+t) : ℂ))
    (hf : ∀ᶠ n in atTop, ∀ t : ℝ, |t| ≤ R → F n t = (f n (y+t) : ℂ))
    (ho : analyticOrderAt g y ≠ ⊤) :
    AnalyticAt ℝ g y ∧ ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      (∀ x ∈ closedBall y ρ, Tendsto (fun n => f n x) atTop (𝓝 (g x))) ∧
      ∀ᶠ n in atTop, AnalyticOnNhd ℝ (f n) (closedBall y ρ) ∧
        zeros (f n) (closedBall y ρ) ≤ analyticOrderAt g y := by
  obtain ⟨ha,he⟩ := translated_order hl.2.1 hg (x := y) (by simpa using hl.1)
  simp only [sub_self,Complex.ofReal_zero] at he
  refine ⟨ha,?_⟩
  filter_upwards [stableOrder R F G hl (he.symm ▸ lt_top_iff_ne_top.mpr ho)] with ρ h
  refine ⟨fun x hx => Metric.tendsto_nhds.mpr fun ε hε => ?_,?_⟩
  · filter_upwards [hf,hl.2.2.2 ε hε] with n hn hn'
    have hx' : |x-y| ≤ R := (Real.dist_eq x y) ▸ ((mem_closedBall.mp hx).trans h.1.le)
    have hh := hn' _ (real_disc.mpr hx')
    rw [hn _ hx',hg _ hx',add_sub_cancel,← Complex.ofReal_sub,Complex.norm_real,← dist_eq_norm] at hh
    exact hh
  filter_upwards [hf,hl.2.2.1,h.2] with n hn hn' hz
  exact ⟨(translated_mass hn' hn h.1).1, (translated_mass hn' hn h.1).2.trans_eq (hz.1.trans he)⟩

end
end SmalePugh.Proof
end

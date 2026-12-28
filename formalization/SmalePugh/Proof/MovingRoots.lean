module

public import SmalePugh.Proof.RealSections
import Mathlib.Tactic.Linarith

/-!
# Simultaneous continuation with no new roots on a compact real interval
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Weight
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Cub Inverse Polynomial
open scoped ContDiff


structure Moving (S : Set ℝ) (R : ℝ) (g w : ℝ → ℝ) : Prop where
  inj : InjOn w S
  roots : ∀ x ∈ S, |w x| < R ∧ g (w x) = 0 ∧ analyticOrderAt g (w x) = 1 ∧
    (x ≠ 0 → 0 < x*w x)
  all : ∀ r, |r| ≤ R → g r = 0 → ∃ x ∈ S, w x = r

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    {g : P → ℝ → ℝ} {p : P} {S : Set ℝ} {R : ℝ}

theorem moving_roots (hf : S.Finite)
    (ha : ∀ r, AnalyticAt ℝ (Function.uncurry g) (p,r))
    (hs : ∀ r, g p r = 0 ↔ r ∈ S)
    (hd : ∀ r ∈ S, deriv (g p) r ≠ 0)
    (hb : ∀ r ∈ S, |r| < R) :
    ∀ᶠ q in 𝓝 p, ∃ w, Moving S R (g q) w := by
  classical
  have h (r : ℝ) (hr : r ∈ S) := one_section (ha r) ((hs r).mpr hr) (hd r hr)
  choose! w hw he h₁ h₂ using h
  have hin : ∀ᶠ q in 𝓝 p, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → w x q ≠ w y q := by
    refine hf.eventually_all.mpr fun x hx => hf.eventually_all.mpr fun y hy => ?_
    by_cases hxy : x = y
    · exact Eventually.of_forall fun _ hn => False.elim (hn hxy)
    have hn : w x p ≠ w y p := by rwa [he x hx,he y hy]
    exact (((hw x hx).sub (hw y hy)).eventually_ne (sub_ne_zero.mpr hn)).mono
      fun _ h' _ => sub_ne_zero.mp h'
  have hroot : ∀ᶠ q in 𝓝 p, ∀ x ∈ S, |w x q| < R ∧ g q (w x q) = 0 ∧
      analyticOrderAt (g q) (w x q) = 1 ∧ (x ≠ 0 → 0 < x*w x q) := by
    refine hf.eventually_all.mpr fun x hx => ?_
    have ht : Tendsto (w x) (𝓝 p) (𝓝 x) := by simpa only [he x hx] using (hw x hx).tendsto
    have hsign : ∀ᶠ q in 𝓝 p, x ≠ 0 → 0 < x*w x q := by
      by_cases hn : x = 0
      · exact Eventually.of_forall fun _ h' => False.elim (h' hn)
      exact ((ht.const_mul x).eventually (lt_mem_nhds (mul_self_pos.mpr hn))).mono
        fun _ h' _ => h'
    filter_upwards [ht.abs.eventually (gt_mem_nhds (hb x hx)),h₂ x hx,hsign] with q hu hq hz
    exact ⟨hu,hq.1,hq.2,hz⟩
  have hu : ∀ᶠ q in 𝓝 p, ∀ r ∈ Metric.closedBall (0:ℝ) R, g q r = 0 → ∃ x ∈ S, w x q = r := by
    apply compact_uniform (isCompact_closedBall _ _)
    intro r _
    by_cases hr : r ∈ S
    · exact (h₁ r hr).mono fun _ h' hz => ⟨r,hr,h'.mp hz⟩
    have hn : g p r ≠ 0 := mt (hs r).mp hr
    exact ((ha r).continuousAt.eventually_ne hn).mono fun _ h' hz => False.elim (h' hz)
  filter_upwards [hin,hroot,hu] with q hi hr hu'
  exact ⟨fun x => w x q,fun x hx y hy hxy => by_contra fun hn => hi x hx y hy hn hxy,
    hr,fun r h => hu' r (by simpa [Metric.mem_closedBall] using h)⟩

end
end SmalePugh.Proof.Weight
end

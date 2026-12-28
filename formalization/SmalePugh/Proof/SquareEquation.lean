module

public import SmalePugh.Proof.ReciprocalFlow
import Mathlib.Tactic.Linarith

/-!
# A uniform a priori estimate for the square of the reciprocal
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Cub
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Polynomial

abbrev Trace := Arc (-1) 1 ℝ
abbrev asTrace (Q : Polynomial ℝ) : Trace := Arc.coeff (-1) 1 Q
abbrev constant (z : ℝ) : Trace := Arc.const (-1) 1 z

def recArc {p : Pair} {r : ℝ} (hr : r ∈ closed p (-1)) (hn : r ≠ 0) : Trace :=
  Arc.restrict (rec_cont hr hn)

theorem recArc_apply {p : Pair} {r : ℝ} (hr : r ∈ closed p (-1)) (hn : r ≠ 0)
    (t : segment) : recArc hr hn t = reciprocal p r t := rfl

theorem rate_square {p : Pair} {r : ℝ} (hr : r ∈ closed p (-1)) (hn : r ≠ 0) :
    Arc.Rate ((recArc hr hn)^2) ((-2:Trace)*asTrace p.1 + (-2:Trace)*asTrace p.2*recArc hr hn) := by
  intro t ht
  have hf := (rec_deriv hr hn ht).pow 2
  rw [Arc.out_mem _ ht]
  have hne := rec_ne hr hn ht
  apply HasDerivWithinAt.congr (hf.congr_deriv ?_)
  · intro x hx; rw [Arc.out_mem _ hx]; rfl
  · rw [Arc.out_mem _ ht]; rfl
  simp only [ContinuousMap.add_apply,ContinuousMap.mul_apply,ContinuousMap.neg_apply,
    show ∀ t : segment, (2:Trace) t = 2 from fun _ => by rw [show (2:Trace) = 1+1 by norm_num]; simp; norm_num,asTrace,Arc.coeff_apply,recArc_apply,
    show ∀ x : ℝ, algebraMap ℝ ℝ x = x from fun _ => rfl]
  dsimp
  field_simp
  ring

theorem square_integral {p : Pair} {r : ℝ} (hr : r ∈ closed p (-1)) (hn : r ≠ 0) :
    recArc hr hn ^ 2 = (constant (r⁻¹ ^ 2) + Arc.J ((-2:Trace)*asTrace p.1)) +
      Arc.J ((-2:Trace)*asTrace p.2*recArc hr hn) := by
  have h := (rate_square hr hn).solution
  have he : (recArc hr hn^2) (Arc.initial _ _) = r⁻¹^2 := by
    rw [ContinuousMap.pow_apply,recArc_apply]
    exact congrArg (· ^ 2) (rec_start hr)
  rwa [he,map_add,← add_assoc] at h

theorem norm_square (f : Trace) : ‖f‖^2 ≤ ‖f^2‖ := by
  rw [← Real.le_sqrt (norm_nonneg _) (norm_nonneg _)]
  apply (f.norm_le (Real.sqrt_nonneg _)).mpr
  intro t
  rw [Real.le_sqrt (norm_nonneg _) (norm_nonneg _),← norm_pow,← ContinuousMap.pow_apply]
  exact (f^2).norm_coe_le_norm _

theorem trace_bound {x b y : Trace} (h : y^2 = x + Arc.J (b*y)) (hb : ‖b‖ ≤ 1) :
    ‖y‖ ≤ ‖x‖ + ‖(Arc.J : Trace →L[ℝ] Trace)‖ + 1 := by
  have hi := norm_square y
  rw [h] at hi
  have h₁ := hi.trans ((norm_add_le _ _).trans
    (add_le_add_right ((Arc.J : Trace →L[ℝ] Trace).le_opNorm (b*y)) _))
  have h₂ := (norm_mul_le b y).trans
    (show ‖b‖*‖y‖ ≤ ‖y‖ from mul_le_of_le_one_left (norm_nonneg _) hb)
  have h₃ := h₁.trans (add_le_add_right (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _)) _)
  by_contra! hh
  have ht : 1 < ‖y‖ := by linarith [norm_nonneg x,norm_nonneg (Arc.J : Trace →L[ℝ] Trace)]
  nlinarith [norm_nonneg x,mul_lt_mul_of_pos_right hh (norm_pos_iff.mpr
    (show y ≠ 0 from norm_pos_iff.mp (by linarith)))]

theorem trace_limit {x b y : ℕ → Trace} {X : Trace} (hx : Tendsto x atTop (𝓝 X))
    (hb : Tendsto b atTop (𝓝 0)) (he : ∀ i, y i^2 = x i + Arc.J (b i*y i)) :
    Tendsto (fun i => y i^2) atTop (𝓝 X) := by
  have hy : IsBoundedUnder (· ≤ ·) atTop (fun i => ‖y i‖) := by
    refine ⟨(‖X‖+1)+‖(Arc.J : Trace →L[ℝ] Trace)‖+1,?_⟩
    change ∀ᶠ i in atTop, ‖y i‖ ≤ _
    filter_upwards [hx.norm.eventually (gt_mem_nhds (by linarith : ‖X‖ < ‖X‖+1)),
      hb.norm.eventually (gt_mem_nhds (by simp : ‖(0:Trace)‖ < 1))] with i hi hj
    exact (trace_bound (he i) (le_of_lt hj)).trans
      (add_le_add_left (add_le_add_left (le_of_lt hi) _) _)
  have ht := hb.zero_mul_isBoundedUnder_le (g := y) hy
  have h := hx.add (Arc.J.continuous.continuousAt.tendsto.comp ht)
  simpa only [Function.comp_def,map_zero,add_zero,← he] using h

end
end SmalePugh.Proof.Cub
end

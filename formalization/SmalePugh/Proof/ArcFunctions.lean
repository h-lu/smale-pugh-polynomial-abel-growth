module

public import SmalePugh.Proof.Chart
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.Linarith

/-!
# Analytic operations on continuous real paths

The square root at the constant path one is obtained from the inverse
function theorem in the uniform norm. It is applied only to factors
bounded away from zero.
-/

set_option autoImplicit false
noncomputable section
open Set Real Filter Topology
open scoped ContDiff
namespace SmalePugh.Proof.Arc
@[expose] public section
variable {a b : ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {F : E → Arc a b ℝ}

def root (g : Arc a b ℝ) : Arc a b ℝ :=
  ⟨fun t => √(g t),g.continuous.sqrt⟩

@[simp] theorem root_apply (g : Arc a b ℝ) (t : uIcc a b) : root g t = √(g t) := rfl

theorem eventually_positive : ∀ᶠ g : Arc a b ℝ in 𝓝 1, ∀ t, 0 < g t := by
  filter_upwards [Metric.ball_mem_nhds (1 : Arc a b ℝ) one_pos] with g hg t
  have ht := (ContinuousMap.dist_apply_le_dist t).trans_lt (Metric.mem_ball.mp hg)
  rw [Real.dist_eq,ContinuousMap.one_apply,abs_lt] at ht
  linarith [ht.1]

theorem root_at_one : ContDiffAt ℝ ω (root : Arc a b ℝ → Arc a b ℝ) 1 := by
  let f : Arc a b ℝ × Arc a b ℝ → Arc a b ℝ := fun z => z.2^2-z.1
  have hf : ContDiffAt ℝ ω f (1,1) := (contDiffAt_snd.pow 2).sub contDiffAt_fst
  have hi : Function.Bijective (fderiv ℝ (fun z => f (1,z)) 1) := by
    have hd : fderiv ℝ (fun z => f (1,z)) 1 = _ :=
      (((hasFDerivAt_id (𝕜 := ℝ) (1 : Arc a b ℝ)).pow 2).sub_const 1).fderiv
    rw [hd]
    refine Function.bijective_iff_has_inverse.mpr ⟨fun y => const a b (1/2) * y,?_,?_⟩
    · intro y
      ext t
      simp [two_smul]
      ring
    · intro y
      ext t
      simp [two_smul]
      ring
  obtain ⟨u,hu,he,hq⟩ := implicit_section hf (by simp) hi
  have hp := hu.continuousAt.tendsto.eventually (he.symm ▸ (eventually_positive (a := a) (b := b)))
  apply hu.congr_of_eventuallyEq
  filter_upwards [hq,hp] with g hg hpos
  change u g ^ 2 - g = (1 : Arc a b ℝ)^2 - 1 at hg
  rw [one_pow,sub_self,sub_eq_zero] at hg
  ext t
  rw [root_apply,← congrArg (fun y : Arc a b ℝ => y t) hg,ContinuousMap.pow_apply]
  exact sqrt_sq (hpos t).le

theorem root_comp (h : ContDiffAt ℝ ω F x) (he : F x = 1) :
    ContDiffAt ℝ ω (fun y => root (F y)) x :=
  (show ContDiffAt ℝ ω root (F x) by rw [he]; exact root_at_one).comp x h

def poly (p : Polynomial ℝ) (g : Arc a b ℝ) : Arc a b ℝ :=
  ∑ i ∈ p.support, const a b (p.coeff i) * g^i

@[simp] theorem poly_apply (p : Polynomial ℝ) (g : Arc a b ℝ) (t : uIcc a b) :
    poly p g t = p.eval (g t) := by
  simp [poly,Polynomial.eval_eq_sum,Polynomial.sum_def,ContinuousMap.sum_apply]

theorem poly_comp (p : Polynomial ℝ) (h : ContDiffAt ℝ ω F x) :
    ContDiffAt ℝ ω (fun y => poly p (F y)) x :=
  ContDiffAt.sum (f := fun i y => const a b (p.coeff i) * (F y)^i)
    (fun i _ => contDiffAt_const.mul (h.pow i))

end
end SmalePugh.Proof.Arc
end

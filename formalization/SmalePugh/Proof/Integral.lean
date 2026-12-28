module

public import SmalePugh.Support.Core
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Algebra.Order.Group.Pointwise.Interval
import Mathlib.Tactic.LinearCombination

/-!
# Integration along an oriented segment

The Volterra method used for the scalar return in the local Abel Chebyshev
project also works with complex state. Here both endpoints are arbitrary.
Time is real, and the derivative of the implicit path equation is taken
over the state field. Its inverse is obtained by an integrating factor on
the whole segment.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace SmalePugh.Proof
@[expose] public section

scoped instance segmentCompact (a b : ℝ) : CompactSpace (uIcc a b) :=
  isCompact_iff_compactSpace.mp isCompact_uIcc

abbrev Arc (a b : ℝ) (K : Type) [RCLike K] := C(uIcc a b, K)

namespace Arc
variable {a b : ℝ} {K : Type} [RCLike K]

def initial (a b : ℝ) : uIcc a b := ⟨a, left_mem_uIcc⟩
def final (a b : ℝ) : uIcc a b := ⟨b, right_mem_uIcc⟩

def out (x : Arc a b K) : ℝ → K := IccExtend inf_le_sup x

@[simp] theorem out_mem (x : Arc a b K) {t : ℝ} (ht : t ∈ uIcc a b) :
    out x t = x ⟨t, ht⟩ := IccExtend_of_mem _ x ht

@[simp] theorem out_initial (x : Arc a b K) : out x a = x (initial a b) :=
  out_mem x left_mem_uIcc
@[simp] theorem out_final (x : Arc a b K) : out x b = x (final a b) :=
  out_mem x right_mem_uIcc

@[fun_prop] theorem continuous_out (x : Arc a b K) : Continuous (out x) :=
  x.continuous.comp continuous_projIcc

def restrict {x : ℝ → K} (h : ContinuousOn x (uIcc a b)) : Arc a b K :=
  ⟨_, continuousOn_iff_continuous_domRestrict.mp h⟩

@[simp] theorem restrict_apply {x : ℝ → K} (h : ContinuousOn x (uIcc a b))
    (t : uIcc a b) : restrict h t = x t := rfl

def const (a b : ℝ) : K →L[K] Arc a b K :=
  ContinuousLinearMap.toSpanSingleton K 1

@[simp] theorem const_apply (z : K) (t : uIcc a b) : const a b z t = z := by
  simp [const]

theorem deriv_primitive (g : Arc a b K) (t : ℝ) :
    HasDerivAt (fun u => ∫ s in a..u, out g s) (out g t) t :=
  intervalIntegral.integral_hasDerivAt_right ((continuous_out g).intervalIntegrable _ _)
    (continuous_out g).stronglyMeasurable.stronglyMeasurableAtFilter (continuous_out g).continuousAt

/-- Integration from the first endpoint, in either orientation. -/
def J : Arc a b K →L[K] Arc a b K :=
  LinearMap.mkContinuous
    { toFun := fun g : Arc a b K =>
        ⟨fun t : uIcc a b => ∫ s in a..(t : ℝ), out g s,
          (continuous_iff_continuousAt.mpr fun u => (deriv_primitive g u).continuousAt).comp
            continuous_subtype_val⟩
      map_add' := fun g u => ContinuousMap.ext fun _ =>
        intervalIntegral.integral_add ((continuous_out g).intervalIntegrable _ _)
          ((continuous_out u).intervalIntegrable _ _)
      map_smul' := fun c g => ContinuousMap.ext fun _ =>
        intervalIntegral.integral_const_mul c (out g) }
    |b-a| (by
      intro g
      apply (ContinuousMap.norm_le _ (mul_nonneg (abs_nonneg _) (norm_nonneg g))).mpr
      intro t
      change ‖∫ s in a..(t : ℝ), out g s‖ ≤ _
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (fun s _ => g.norm_coe_le_norm (projIcc _ _ inf_le_sup s))).trans ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (abs_sub_left_of_mem_uIcc t.2) (norm_nonneg _))

theorem J_apply (g : Arc a b K) (t : uIcc a b) :
    J g t = ∫ s in a..(t : ℝ), out g s := rfl

@[simp] theorem J_initial (g : Arc a b K) : J g (initial a b) = 0 :=
  intervalIntegral.integral_same

theorem J_eq (g : Arc a b K) {f : ℝ → K} (h : ∀ t : uIcc a b, g t = f t)
    (t : uIcc a b) : J g t = ∫ s in a..(t : ℝ), f s := by
  apply intervalIntegral.integral_congr
  intro s hs
  rw [out_mem g (uIcc_subset_uIcc_left t.2 hs)]
  exact h _

def Rate (x g : Arc a b K) : Prop :=
  ∀ t ∈ uIcc a b, HasDerivWithinAt (out x) (out g t) (uIcc a b) t

theorem rate_J (g : Arc a b K) : Rate (J g) g := by
  intro t ht
  apply (deriv_primitive g t).hasDerivWithinAt.congr
  · exact fun _ hs => out_mem (J g) hs
  · exact out_mem (J g) ht

theorem rate_const (r : K) : Rate (const a b r) 0 := by
  intro t _
  rw [show out (const a b r) = fun _ => r from funext fun _ => const_apply _ _]
  exact hasDerivWithinAt_const _ _ _

def E (g : Arc a b K) : Arc a b K :=
  ⟨fun t => NormedSpace.exp (g t), NormedSpace.exp_continuous.comp g.continuous⟩

@[simp] theorem E_apply (g : Arc a b K) (t : uIcc a b) :
    E g t = NormedSpace.exp (g t) := rfl

theorem E_cancel (g : Arc a b K) : E g * E (-g) = 1 := by
  ext t
  simp only [ContinuousMap.mul_apply, E_apply, ContinuousMap.neg_apply,
    ← NormedSpace.exp_add, add_neg_cancel, NormedSpace.exp_zero, ContinuousMap.one_apply]

namespace Rate
variable {x y f g : Arc a b K}

theorem integral (hx : Rate x g) (t : uIcc a b) : J g t = x t - x (initial a b) := by
  rw [← out_initial, ← out_mem x t.2]
  apply intervalIntegral.integral_eq_sub_of_hasDeriv_right (continuous_out x).continuousOn
    _ ((continuous_out g).intervalIntegrable _ _)
  intro s hs
  have ht : uIcc a (t : ℝ) ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
  have h := (hx s (uIcc_subset_uIcc_left t.2 (mem_of_mem_nhds ht))).mono
    (uIcc_subset_uIcc_left t.2)
  exact (h.hasDerivAt ht).hasDerivWithinAt

theorem sub (hx : Rate x f) (hy : Rate y g) : Rate (x-y) (f-g) :=
  fun t ht => (hx t ht).sub (hy t ht)

theorem add (hx : Rate x f) (hy : Rate y g) : Rate (x+y) (f+g) :=
  fun t ht => (hx t ht).add (hy t ht)

theorem mul (hx : Rate x f) (hy : Rate y g) : Rate (x*y) (f*y+x*g) :=
  fun t ht => (hx t ht).mul (hy t ht)

theorem neg (hx : Rate x f) : Rate (-x) (-f) :=
  fun t ht => (hx t ht).neg

theorem exp (hx : Rate x f) : Rate (E x) (E x * f) :=
  fun t ht => hasDerivAt_exp.comp_hasDerivWithinAt t (hx t ht)

theorem congr (hx : Rate x f) (he : f = g) : Rate x g := he ▸ hx

theorem solution (hx : Rate x g) : x = const a b (x (initial a b)) + J g := by
  ext t
  rw [ContinuousMap.add_apply, const_apply, hx.integral t, add_sub_cancel]

/-- Variation of constants, including the zero forcing term and reverse time. -/
theorem variation (hx : Rate x (g*x+f)) :
    x = E (J g) * (const a b (x (initial a b)) + J (E (-J g)*f)) := by
  have h : Rate (E (-J g)*x) (E (-J g)*f) :=
    ((rate_J g).neg.exp.mul hx).congr (by ring)
  have he := congrArg (E (J g) * ·) h.solution
  rw [← mul_assoc, E_cancel, one_mul, ContinuousMap.mul_apply, E_apply, ContinuousMap.neg_apply,
      J_initial, neg_zero, NormedSpace.exp_zero, one_mul] at he
  exact he

theorem homogeneous (hx : Rate x (g*x)) (t : uIcc a b) :
    x t = x (initial a b) * NormedSpace.exp (J g t) := by
  have h : Rate x (g*x + 0) := hx.congr (add_zero _).symm
  simpa only [mul_zero, map_zero, add_zero, ContinuousMap.mul_apply, E_apply, const_apply,
    zero_mul, mul_comm] using DFunLike.congr_fun h.variation t
end Rate

/-- The Volterra derivative is invertible on every finite segment. -/
theorem invertible (g : Arc a b K) :
    Function.Bijective (fun x => x - J (g*x)) := by
  constructor
  · intro x y h
    have he : x-y = J (g*(x-y)) := by
      rw [mul_sub, map_sub]
      linear_combination h
    have hd : Rate (x-y) (g*(x-y)) := by
      nth_rw 1 [he]
      exact rate_J _
    have hi : (x-y) (initial a b) = 0 := by rw [he, J_initial]
    apply sub_eq_zero.mp
    ext t
    rw [hd.homogeneous t, hi, zero_mul]
    rfl
  · intro u
    let z := E (J g) * J (E (-J g) * (g*u))
    have hz : Rate z (g*(z+u)) := by
      apply ((rate_J g).exp.mul (rate_J (E (-J g) * (g*u)))).congr
      rw [← mul_assoc (E (J g)) (E (-J g)), E_cancel, one_mul]
      unfold z
      ring
    refine ⟨z+u, ?_⟩
    change z+u - J (g*(z+u)) = u
    have hi : z (initial a b) = 0 := by simp [z]
    ext t
    rw [ContinuousMap.sub_apply, hz.integral, hi, ContinuousMap.add_apply]
    ring

end Arc
end
end SmalePugh.Proof
end

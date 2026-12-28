module

public import SmalePugh.Proof.RationalVariation
import Mathlib.Tactic.Linarith

/-!
# Varying the multiplier of the extra graph with the same endpoint constraint
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Generic
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Arc Polynomial Kinetics

variable {P g : Polynomial ℝ}

theorem line_degree (P W : Polynomial ℝ) (s : ℝ) :
    (line P W s).natDegree ≤ max P.natDegree W.natDegree :=
  (natDegree_add_le _ _).trans (max_le_max le_rfl (natDegree_C_mul_le _ _))

theorem window_degree (g : Polynomial ℝ) : (window g).natDegree ≤ g.natDegree+2 := by
  apply natDegree_mul_le.trans
  have h := natDegree_sub_le (1 : Polynomial ℝ) X
  have h' := natDegree_mul_le (p := (X : Polynomial ℝ)) (q := 1-X)
  rw [natDegree_X] at h'
  rw [natDegree_X,natDegree_one] at h
  omega

@[simp] theorem line_base (P g : Polynomial ℝ) (s : ℝ) : base (line P (window g) s) = base P :=
  by simp [line,window,base]

theorem loop_near (g : Polynomial ℝ) (hp : PositiveLoop P) :
    ∀ᶠ s in 𝓝 (0:ℝ), PositiveLoop (line P (window g) s) := by
  have he : ∀ᶠ s in 𝓝 (0:ℝ), ∀ t ∈ Icc (0:ℝ) 1, 0 < (line P (window g) s).eval t := by
    apply compact_uniform isCompact_Icc
    intro t ht
    have hc : Continuous (fun z : ℝ × ℝ => P.eval z.2 + z.1 * (window g).eval z.2) :=
      (P.continuous.comp continuous_snd).add
        (continuous_fst.mul ((window g).continuous.comp continuous_snd))
    simp only [line,eval_add,eval_mul,eval_C]
    exact hc.continuousAt.eventually (lt_mem_nhds (by simpa using hp.2 t ht))
  exact he.mono fun s hs => ⟨by simp [line,window,hp.1],hs⟩

theorem test_derivative (hg : ChangesSign g) (hp : PositiveLoop P) :
    let v := -(∫ t in (0:ℝ)..1, t*(1-t)*g.eval t^2/P.eval t^2)
    HasDerivAt (fun s => test g (line P (window g) s)) v 0 ∧ v < 0 := by
  let H (s : ℝ) := line P (window g) s
  let Y (s : ℝ) := lift g * Ring.inverse (lift (H s))
  have hh : ∀ t, 0 < lift (H 0) t := fun t => by
    simpa only [H,line_zero,lift_eval] using hp.2 _ (index_mem t)
  have ha : AnalyticAt ℝ Y 0 :=
    analyticAt_const.mul (inverse_analytic (analytic_line _ _ _ _ _) hh)
  let V := deriv Y 0
  have hd : HasDerivAt Y V 0 := ha.differentiableAt.hasDerivAt
  have he : ∀ᶠ s in 𝓝 (0:ℝ), IsUnit (lift (H s)) :=
    inverse_near (deriv_lift P (window g) 0).continuousAt hh
  have hz : V * lift (H 0) + Y 0 * lift (window g) = 0 := by
    apply (hd.mul (deriv_lift P (window g) 0)).unique
    apply (hasDerivAt_const _ (lift g)).congr_of_eventuallyEq
    filter_upwards [he] with s hs
    exact (mul_assoc _ _ _).trans (by rw [Ring.inverse_mul_cancel _ hs,mul_one])
  have hw (t : Index) : (-V) t = (lift (window g)*lift g) t / P.eval (t:ℝ)^2 := by
    have h := DFunLike.congr_fun hz t
    simp only [ContinuousMap.add_apply,ContinuousMap.mul_apply,ContinuousMap.zero_apply,Y,
      inv_apply (unit_of_pos hh)] at h
    simp only [H,line_zero,lift_eval] at h
    have ht := hp.2 _ (index_mem t)
    rw [ContinuousMap.neg_apply,ContinuousMap.mul_apply,lift_eval,lift_eval]
    field_simp at h ⊢
    linarith
  have hh' : HasDerivAt (fun s => J (Y s) (final 0 1)) (J V (final 0 1)) 0 :=
    (ContinuousMap.evalCLM ℝ (M := ℝ) (final 0 1)).hasFDerivAt.comp_hasDerivAt _
      (J (K := ℝ) (a := 0) (b := 1) |>.hasFDerivAt.comp_hasDerivAt _ hd)
  have ht : HasDerivAt (fun s => test g (H s)) (J V (final 0 1)) 0 := by
    apply hh'.congr_of_eventuallyEq
    filter_upwards [he] with s hs
    symm
    apply J_eq (f := fun t => g.eval t / (H s).eval t)
    intro t
    simp only [Y,ContinuousMap.mul_apply,inv_apply hs,lift_eval,div_eq_mul_inv]
  have hi : (∫ t in (0:ℝ)..1, t*(1-t)*g.eval t^2/P.eval t^2) = J (-V) (final 0 1) := by
    symm
    apply J_eq (f := fun t => t*(1-t)*g.eval t^2/P.eval t^2)
    intro t
    rw [hw]
    simp only [ContinuousMap.mul_apply,lift_eval,window,eval_mul,eval_X,eval_sub,eval_one]
    ring
  dsimp only
  rw [hi]
  refine ⟨by simpa using ht,neg_neg_of_pos (integral_positive zero_lt_one ?_ ?_)⟩
  · intro t
    rw [hw]
    exact div_nonneg ((window_weight hg).1 t) (sq_nonneg _)
  · obtain ⟨t,ht⟩ := (window_weight hg).2
    exact ⟨t,(hw t).symm ▸ div_pos ht (sq_pos_of_pos (hp.2 _ (index_mem t)))⟩

end
end SmalePugh.Proof.Generic
end

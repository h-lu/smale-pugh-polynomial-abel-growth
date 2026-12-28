module

public import SmalePugh.Proof.ScalarODE
public import SmalePugh.Proof.Integral

/-!
# Stability under an integrated perturbation of the velocity

The primitive of the defect is added to the reference path. This produces
an approximate solution with uniform defect, to which Grönwall applies.
No pointwise smallness at either endpoint is needed.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal
namespace SmalePugh.Proof.Scalar
open Support
@[expose] public section

def errorBound (K : ℝ≥0) (T B : ℝ) := gronwallBound 0 K (K*B) T + B

theorem error_limit (K : ℝ≥0) (T : ℝ) :
    Tendsto (errorBound K T) (𝓝 0) (𝓝 0) := by
  have hc : Continuous (errorBound K T) :=
    ((gronwallBound_continuous_ε 0 K T).comp (continuous_const.mul continuous_id)).add continuous_id
  simpa only [errorBound,mul_zero,gronwallBound_ε0_δ0,add_zero] using hc.tendsto 0

variable {a b r : ℝ} {F G : RHS} {x y w : ℝ → ℝ} {K : ℝ≥0}

theorem integral_defect (hab : a ≤ b) (hw : ContinuousOn w (Icc a b))
    (hf : ContinuousOn x (Icc a b)) (hle : ∀ t ∈ Icc a b, |x t| ≤ w t) :
    ∃ u, Follows (fun t _ => x t) a b 0 u ∧
      ∀ t ∈ Icc a b, |u t| ≤ ∫ s in a..b, w s := by
  have hs : uIcc a b = Icc a b := uIcc_of_le hab
  let f := Arc.restrict (show ContinuousOn x (uIcc a b) by rwa [hs])
  have he (t) (ht : t ∈ uIcc a b) : Arc.out f t = x t := Arc.out_mem f ht
  have hn (t) (ht : t ∈ Icc a b) : 0 ≤ w t := (abs_nonneg _).trans (hle t ht)
  refine ⟨Arc.out (Arc.J f),⟨by rw [Arc.out_initial,Arc.J_initial], (Arc.continuous_out _).continuousOn,?_⟩,?_⟩
  · intro t ht
    have h := Arc.rate_J f t ht
    rw [he _ ht] at h
    exact h
  · intro t ht
    have h : t ∈ uIcc a b := hs.symm ▸ ht
    rw [Arc.out_mem _ h,Arc.J_eq f (f := x) (fun _ => rfl)]
    change |∫ s in a..t, x s| ≤ _
    rw [← Real.norm_eq_abs]
    have hw' : IntervalIntegrable w volume a b :=
      ContinuousOn.intervalIntegrable (by rwa [hs])
    have ht' : IntervalIntegrable w volume a t := hw'.mono_set (uIcc_subset_uIcc_left h)
    have hn' : 0 ≤ᵐ[volume.restrict (Ioc a b)] w :=
      (ae_restrict_mem measurableSet_Ioc).mono fun s h => hn s (Ioc_subset_Icc_self h)
    refine le_trans ?_ (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2 hn' hw')
    refine intervalIntegral.norm_integral_le_of_norm_le ht.1
      (Eventually.of_forall fun s hs => ?_) ht'
    rw [Real.norm_eq_abs]
    exact hle s ⟨hs.1.le,hs.2.trans ht.2⟩

theorem integral_stability (h : ∀ t ∈ Icc a b, LipschitzWith K (G t))
    (hx : Follows F a b r x) (hy : Follows G a b r y)
    (hw : ContinuousOn w (Icc a b))
    (hf : ContinuousOn (fun t => G t (x t) - F t (x t)) (Icc a b))
    (hle : ∀ t ∈ Icc a b, |G t (x t) - F t (x t)| ≤ w t) (t) (ht : t ∈ Icc a b) :
    dist (y t) (x t) ≤ errorBound K (b-a) (∫ s in a..b, w s) := by
  have hab := ht.1.trans ht.2
  obtain ⟨u,hu,hb⟩ := integral_defect hab hw hf hle
  let B := ∫ s in a..b, w s
  have hB : 0 ≤ B := (abs_nonneg _).trans (hb _ ht)
  let z := fun s => x s + u s
  have hz : Follows (fun s _ => G s (x s)) a b r z := by
    refine ⟨by simp [z,hx.1,hu.1],hx.2.1.add hu.2.1,fun s hs => ?_⟩
    simpa only [add_sub_cancel] using! (hx.2.2 s hs).add (hu.2.2 s hs)
  have hd (s) (hs : s ∈ Icc a b) : dist (z s) (x s) ≤ B := by
    rw [Real.dist_eq,show z s - x s = u s from add_sub_cancel_left _ _]
    exact hb _ hs
  have hc := compare (ε := K*B) h hy hz (fun s hs =>
    (h s hs).dist_le_mul _ _ |>.trans
      (mul_le_mul_of_nonneg_left ((dist_comm _ _).le.trans (hd s hs)) K.coe_nonneg)) t ht
  rw [dist_self] at hc
  exact (dist_triangle _ (z t) _).trans (add_le_add
    (hc.trans (gronwallBound_mono le_rfl (mul_nonneg K.coe_nonneg hB) K.coe_nonneg
      (sub_le_sub_right ht.2 _))) (hd t ht))

end
end SmalePugh.Proof.Scalar
end

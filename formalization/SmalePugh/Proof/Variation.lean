module

public import SmalePugh.Proof.Chart

/-!
# Positive comparison for a scalar forcing and regularity of return charts
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace SmalePugh.Proof
public section

namespace Arc

variable {a b : ℝ} {x y g w : Arc a b ℝ}

theorem integral_positive (hab : a < b) (hw : ∀ t, 0 ≤ w t) (hw' : ∃ t, 0 < w t) :
    0 < J w (final a b) := by
  apply intervalIntegral.integral_pos hab (continuous_out w).continuousOn
  · exact fun t _ => hw (projIcc _ _ inf_le_sup t)
  · obtain ⟨t,ht⟩ := hw'
    exact ⟨t,(uIcc_of_le hab.le) ▸ t.2,by rwa [out_mem w t.2]⟩

theorem response {δ : ℝ} (hab : a < b) (hw : ∀ t, 0 ≤ w t) (hw' : ∃ t, 0 < w t)
    (hi : x (initial a b) = 0) (hx : Rate x (g*x + const a b δ*w)) :
    ∃ m : ℝ, 0 < m ∧ x (final a b) = δ*m := by
  have hp (t : uIcc a b) : 0 < E (-J g) t := by
    rw [E_apply,← Real.exp_eq_exp_ℝ]
    exact Real.exp_pos _
  have hq := integral_positive (w := E (-J g)*w) hab
    (fun t => mul_nonneg (hp t).le (hw t))
    (by obtain ⟨t,ht⟩ := hw'; exact ⟨t,mul_pos (hp t) ht⟩)
  let t := final a b
  have he : 0 < E (J g) t := by
    rw [E_apply,← Real.exp_eq_exp_ℝ]
    exact Real.exp_pos _
  have hm : E (-J g)*(const a b δ*w) = δ • (E (-J g)*w) := by
    ext s
    simp only [ContinuousMap.mul_apply,const_apply,ContinuousMap.smul_apply,smul_eq_mul]
    ring
  refine ⟨_,mul_pos he hq,?_⟩
  rw [hx.variation,hi,map_zero,zero_add,hm,map_smul,ContinuousMap.mul_apply,
    ContinuousMap.smul_apply,smul_eq_mul]
  exact mul_left_comm _ _ _

theorem shifted_diff {A B : Arc a b ℝ} {δ r : ℝ} (hab : a < b) (hw : ∀ t, 0 ≤ w t)
    (hw' : ∃ t, 0 < w t) (hx : IVP A B r x) (hy : y (initial a b) = r)
    (hd : Rate y (law A B y + const a b δ*w)) :
    ∃ m : ℝ, 0 < m ∧ y (final a b) - x (final a b) = δ*m := by
  apply response (x := y-x) (g := secant A B y x) hab hw hw'
  · exact sub_eq_zero.mpr (hy.trans hx.1.symm)
  · exact (hd.sub hx.2).congr (by unfold law secant; ring)

end Arc

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {T : ℝ × E → ℝ} {r : ℝ} {p : E}

omit [CompleteSpace E] in
theorem partial_first (h : DifferentiableAt ℝ T (r,p)) :
    HasDerivAt (fun s => T (s,p)) (fderiv ℝ T (r,p) (1,0)) r :=
  h.hasFDerivAt.comp_hasDerivAt r ((hasDerivAt_id' r).prodMk (hasDerivAt_const r p))

omit [CompleteSpace E] in
theorem positive_chart (h : ContDiffAt ℝ ω T (r,p))
    (hp : 0 < deriv (fun s => T (s,p)) r) :
    ∀ᶠ z in 𝓝 (r,p), ContinuousAt T z ∧
      AnalyticAt ℝ (fun s => T (s,z.2)) z.1 ∧ 0 < deriv (fun s => T (s,z.2)) z.1 := by
  have hc := (h.continuousAt_fderiv (by simp)).clm_apply
    (continuousAt_const (y := ((1,0) : ℝ × E)))
  rw [(partial_first (h.differentiableAt (by simp))).deriv] at hp
  filter_upwards [h.eventually (by simp),hc.tendsto.eventually (lt_mem_nhds hp)] with z hz hpos
  refine ⟨hz.continuousAt,?_,?_⟩
  · exact (hz.comp z.1 (contDiffAt_id.prodMk contDiffAt_const)).analyticAt
  · rw [(partial_first (hz.differentiableAt (by simp))).deriv]
    exact hpos

end
end SmalePugh.Proof
end

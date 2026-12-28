module

public import SmalePugh.Proof.Crossings
public import SmalePugh.Proof.Reciprocal
import Mathlib.Tactic.Linarith

/-!
# Preparation in reciprocal coordinates

Different selected graphs can use different tubes. The shift of B is
common to all of them and is chosen outside the one exceptional mean.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof
open Support Support.Planar
public section

theorem analytic_poly (p : Polynomial ℝ) (x : ℝ) :
    AnalyticAt ℝ (fun t => p.eval t) x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval_add] using! hp.add hq
  | monomial n a =>
    simp only [Polynomial.eval_monomial]
    exact analyticAt_const.mul (analyticAt_id.pow n)

variable {p : Pair} {l u r : ℝ} {pos : Bool}

theorem interval_ne_zero (hs : 0 < l ∨ u < 0) {v : ℝ} (hv : v ∈ Ioo l u) : v ≠ 0 :=
  hs.elim (fun h => (h.trans hv.1).ne') (fun h => (hv.2.trans h).ne)

theorem analytic_reciprocal (p : Pair) (hs : 0 < l ∨ u < 0) :
    AnalyticOnNhd ℝ (Function.uncurry (reciprocal p)) (univ ×ˢ Ioo l u) := by
  intro z hz
  exact ((analytic_poly p.2 z.1).comp analyticAt_fst).neg.sub
    (((analytic_poly p.1 z.1).comp analyticAt_fst).div analyticAt_snd (interval_ne_zero hs hz.2))

theorem strict_tube {v : ℝ → ℝ} (hc : ContinuousOn v (Icc 0 1))
    (h : ∀ t ∈ Icc (0:ℝ) 1, 0 < r*v t) (hp : pos = true → 0 < r) :
    ∃ l u : ℝ, l < u ∧ (0 < l ∨ u < 0) ∧ (pos = true → 0 < l) ∧
      ∀ t ∈ Icc (0:ℝ) 1, v t ∈ Ioo l u := by
  have hi := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  obtain ⟨a,ha,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨_,hi⟩ hc
  obtain ⟨b,hb,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨_,hi⟩ hc
  rcases mul_pos_iff.mp (h a ha) with h₁ | h₁
  · refine ⟨v a/2,v b+1,?_,Or.inl (half_pos h₁.2),fun _ => half_pos h₁.2,?_⟩
    · linarith [h₁.2,show v a ≤ v b from hmin hb]
    · exact fun t ht => ⟨(half_lt_self h₁.2).trans_le (hmin ht),
        lt_add_of_le_of_pos (hmax ht) one_pos⟩
  · have h₂ := ((mul_pos_iff.mp (h b hb)).resolve_left (fun e => h₁.1.not_ge e.1.le)).2
    refine ⟨v a-1,v b/2,?_,Or.inr (by linarith),fun he =>
      (h₁.1.not_ge (hp he).le).elim,fun t ht => ⟨?_,?_⟩⟩
    · linarith [show v a ≤ v b from hmin hb]
    · exact (sub_lt_self _ one_pos).trans_le (hmin ht)
    · exact (show v t ≤ v b from hmax ht).trans_lt (by linarith)

theorem reciprocal_isolated (hr : r ∈ isolated p 0) (hn : r ≠ 0)
    (hp : pos = true → 0 < r) :
    ∃ l u : ℝ, l < u ∧ (0 < l ∨ u < 0) ∧ (pos = true → 0 < l) ∧
      IsolatedAt (reciprocal p) (univ ×ˢ Ioo l u) r⁻¹ := by
  let v := fun t => (path p 0 r t)⁻¹
  obtain ⟨hs,hv⟩ := (reciprocalLaw p r hn).1 _ (path_solves hr.1.1)
  have hs' (t) (ht : t ∈ Icc (0:ℝ) 1) : 0 < r⁻¹*v t := by
    have h := inv_pos.mpr (hs t ht)
    rw [mul_inv_rev,mul_comm] at h
    exact h
  obtain ⟨l,u,hlu,hsg,hpos,hmem⟩ := strict_tube (pos := pos)
    (Scalar.on_segment zero_le_one hv).1 hs' (fun h => inv_pos.mpr (hp h))
  refine ⟨l,u,hlu,hsg,hpos,⟨v,hv,congrArg Inv.inv hr.1.2,
    fun t ht => ⟨mem_univ _,hmem t ht⟩⟩,?_⟩
  obtain ⟨ε,hε,hiso⟩ := hr.2
  have hc : Tendsto (fun y : ℝ => y⁻¹) (𝓝 r⁻¹) (𝓝 r) := by
    simpa using! (continuousAt_id.inv₀ (inv_ne_zero hn)).tendsto
  obtain ⟨η,hη,hcl⟩ := Metric.eventually_nhds_iff.mp
    (hc.eventually (eventually_mem_set.mpr (Metric.ball_mem_nhds _ hε)))
  refine ⟨η,hη,?_⟩
  rintro s hs ⟨z,hz,he,hu⟩
  have hzn (t) (ht : t ∈ Icc (0:ℝ) 1) := interval_ne_zero hsg (hu t ht).2
  have hsn : s ≠ 0 := he ▸ hzn 1 (right_mem_Icc.mpr zero_le_one)
  have hx := (reciprocalLaw p s⁻¹ (inv_ne_zero hsn)).2 z (by rwa [inv_inv]) hzn
  have hfix : s⁻¹ ∈ closed p 0 :=
    ⟨⟨_,hx⟩,(eq_return hx).symm.trans (congrArg Inv.inv he)⟩
  have hd : |s⁻¹-r| < ε := by
    simpa only [Metric.mem_ball,Real.dist_eq] using hcl (show dist s r⁻¹ < η by rwa [Real.dist_eq])
  simpa only [inv_inv] using congrArg Inv.inv (hiso _ hfix hd)

theorem mean_shift (p : Pair) (δ : ℝ) :
    meanB (p.1,p.2 + Polynomial.C δ) = meanB p + δ := by
  simp only [meanB,Polynomial.eval_add,Polynomial.eval_C]
  rw [intervalIntegral.integral_add (p.2.continuous.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const,sub_zero,one_smul]

theorem degree_shift (δ : ℝ) {d : ℕ} (h : DegreeLE p d) :
    DegreeLE (p.1,p.2 + Polynomial.C δ) d :=
  ⟨h.1,(Polynomial.natDegree_add_le _ _).trans (max_le h.2 (by simp))⟩

theorem shift_reciprocal (p : Pair) (δ : ℝ) :
    reciprocal (p.1,p.2 + Polynomial.C (-δ)) = Scalar.shift (reciprocal p) δ := by
  funext t x
  simp only [reciprocal,Polynomial.eval_add,Polynomial.eval_C,Scalar.shift]
  ring

theorem prepare : Prepare := by
  intro p pos N r h V ho hV ε hε
  choose l u hlu hs hp hi using fun i => reciprocal_isolated (h.2 i).1 (h.2 i).2.1
    (pos := pos) (h.2 i).2.2
  have hin : Function.Injective (fun i => (r i)⁻¹) := inv_injective.comp h.1
  obtain ⟨plus,hsh⟩ := Scalar.simultaneous hin (fun i => isOpen_univ.prod isOpen_Ioo)
    (fun i => analytic_reciprocal p (hs i)) hi (V := V) (fun i => ho.mem_nhds (hV i))
  have hmean : ∀ᶠ δ in 𝓝[>] (0:ℝ), meanB p + -Scalar.oriented plus δ ≠ 0 := by
    by_cases hz : meanB p = 0
    · filter_upwards [self_mem_nhdsWithin] with δ hd
      have hn := (Scalar.oriented_abs plus (show 0 < δ from hd)).trans_ne (show δ ≠ 0 from ne_of_gt hd)
      simpa [hz] using abs_ne_zero.mp hn
    · have hc := tendsto_const_nhds (x := meanB p) |>.add (Scalar.oriented_limit plus).neg
      exact hc.eventually (eventually_ne_nhds (by simpa))
  obtain ⟨δ,hδ,hm,I,hI,hb⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hε)).and
    (hmean.and hsh)).exists
  refine ⟨-Scalar.oriented plus δ,?_,?_,?_,fun _ => degree_shift _,I,hI,fun i => ?_⟩
  · rw [abs_neg,Scalar.oriented_abs _ hδ.1]; exact hδ.1
  · rw [abs_neg,Scalar.oriented_abs _ hδ.1]; exact hδ.2
  · rw [mean_shift]; exact hm
  · obtain ⟨hsub,j,hR⟩ := hb i
    exact ⟨hsub,l j,u j,hlu j,hs j,hp j,by rw [shift_reciprocal]; exact hR⟩

end
end SmalePugh.Proof
end

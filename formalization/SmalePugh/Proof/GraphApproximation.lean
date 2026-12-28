module

public import SmalePugh.Proof.GraphJet
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Simultaneous C¹ approximation and exact endpoint correction
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Compress
open Support Support.Lens Support.Flow Support.Planar Support.Compression
public section

variable {m n d : ℕ} {ε : ℝ} {f : ℝ → ℝ}

theorem Approx.poly (hm : m ≤ n) (hd : d+2 ≤ capacity n m)
    {P : Polynomial ℝ} (hp : P.natDegree ≤ d) :
    Approx m n (fun t => P.eval t) := by
  simp only [Polynomial.eval_eq_sum,Polynomial.sum_def]
  exact sum _ fun i hi => (power hm ((Polynomial.le_natDegree_of_mem_supp _ hi).trans
    hp |>.trans_lt (by omega))).scale _

theorem Approx.primitive (hm : m ≤ n) (hd : d+2 ≤ capacity n m)
    (p : Pair) (hp : DegreeLE p d) : Approx m n (q p) := by
  have he : q p = fun t => (∑ i ∈ p.2.support, p.2.coeff i / (i+1 : ℝ) * t^(i+1))
      - meanB p * t := by
    ext t
    rw [q,intervalIntegral.integral_sub (p.2.continuous.intervalIntegrable _ _)
      intervalIntegrable_const, intervalIntegral.integral_const,sub_zero,smul_eq_mul,
      mul_comm t]
    congr 1
    simp only [Polynomial.eval_eq_sum,Polynomial.sum_def]
    rw [intervalIntegral.integral_finsetSum (f := fun i x => p.2.coeff i * x^i)
      (fun i _ => (continuous_const.mul (continuous_id'.pow _)).intervalIntegrable _ _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_const_mul,integral_pow,zero_pow (by omega),sub_zero]
    ring
  rw [he]
  refine sub (sum _ fun i hi => (power hm ?_).scale _) ?_
  · have := (Polynomial.le_natDegree_of_mem_supp _ hi).trans hp.2
    omega
  · simpa using (power hm (b := 1) (by omega)).scale (meanB p)

theorem partial_second {H : ℝ × ℝ → ℝ} {η t : ℝ} (h : DifferentiableAt ℝ H (η,t)) :
    HasDerivAt (fun s => H (η,s)) (fderiv ℝ H (η,t) (0,1)) t :=
  h.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t η).prodMk (hasDerivAt_id' t))

theorem uniform_C1 {H : ℝ × ℝ → ℝ} (h : ContDiff ℝ 1 H) (he : ∀ t, H (0,t) = f t)
    (hε : 0 < ε) :
    ∀ᶠ η in 𝓝 (0 : ℝ), CloseC1 (Icc 0 1) ε (fun t => H (η,t)) f := by
  let g (z : ℝ × ℝ) := fderiv ℝ H z (0,1)
  have hg : Continuous g := (h.continuous_fderiv one_ne_zero).clm_apply continuous_const
  let S := {z : ℝ × ℝ | |H z - H (0,z.2)| + |g z - g (0,z.2)| < ε}
  have ho : IsOpen S := by
    have hc := continuous_const (y := (0:ℝ)) |>.prodMk (continuous_snd (X := ℝ) (Y := ℝ))
    exact isOpen_lt ((h.continuous.sub (h.continuous.comp hc)).abs.add
      (hg.sub (hg.comp hc)).abs) continuous_const
  obtain ⟨u,v,hu,_,hu',hv,hsub⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0:ℝ))) (isCompact_Icc (a := (0:ℝ)) (b := 1)) ho
    (by rintro ⟨x,t⟩ ⟨hx,_⟩; change x = 0 at hx; simp [S,hx,hε])
  rw [← show (fun t => H (0,t)) = f from funext he]
  filter_upwards [hu.mem_nhds (hu' (mem_singleton 0))] with η hη t ht
  have d (x : ℝ) := partial_second (h.differentiable one_ne_zero (x,t))
  refine ⟨(d η).differentiableAt,(d 0).differentiableAt,?_⟩
  rw [(d η).deriv,(d 0).deriv]
  exact hsub (show (η,t) ∈ u ×ˢ v from ⟨hη,hv ht⟩)

theorem Approx.correct (ha : Approx m n f) (hn : 1 ≤ n) (h₀ : f 0 = 0) (h₁ : f 1 = 0)
    (hε : 0 < ε) : ∀ᶠ η in 𝓝[>] (0 : ℝ),
      ∃ P : BiPoly, P.totalDegree ≤ n ∧ val P 0 (graph m η 0) = 0 ∧
      val P 1 (graph m η 1) = 0 ∧
      CloseC1 (Icc 0 1) ε (fun t => val P t (graph m η t)) f := by
  obtain ⟨H,h,hf,hg⟩ := ha
  let U (z : ℝ × ℝ) := H z - H (z.1,0) - (H (z.1,1)-H (z.1,0))*z.2
  have hu : ContDiff ℝ 1 U := by unfold U; fun_prop
  have he : ∀ t, U (0,t) = f t := by simp [U,hf,h₀,h₁]
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (uniform_C1 hu he hε),
    self_mem_nhdsWithin] with η hη hpos
  obtain ⟨G,hG,hg'⟩ := hg η hpos
  obtain ⟨P,hP,hval⟩ := ((hG.sub (Represented.const (H (η,0)))).sub
    ((Represented.const (H (η,1) - H (η,0))).mul Represented.first)).mono
    (show max (max n 0) (0+1) ≤ n by omega)
  have hv : (fun t => val P t (graph m η t)) = fun t => U (η,t) := by
    ext t
    exact (hval (t,graph m η t)).trans (by simp only [hg',U])
  exact ⟨P,hP,by simpa [U] using congrFun hv 0,by simpa [U] using congrFun hv 1,
    by rwa [hv]⟩

theorem Approx.close (ha : Approx m n f) (hε : 0 < ε) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∃ P : BiPoly, P.totalDegree ≤ n ∧
      CloseC1 (Icc 0 1) ε (fun t => val P t (graph m η t)) f := by
  obtain ⟨H,h,hf,hg⟩ := ha
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (uniform_C1 h hf hε),
    self_mem_nhdsWithin] with η hη hpos
  obtain ⟨G,⟨P,hP,hval⟩,hg'⟩ := hg η hpos
  have hv : (fun t => val P t (graph m η t)) = fun t => H (η,t) :=
    funext fun t => (hval (t,graph m η t)).trans (hg' t)
  exact ⟨P,hP,by rwa [hv]⟩

theorem graphApproximation : GraphApproximation := by
  intro m n d p hm hmn hd hp ε hε
  have hq := Approx.primitive hmn hd p hp
  have ha := (Approx.poly hmn hd hp.1).sub (hq.scale (meanB p))
  filter_upwards [hq.correct (hm.trans hmn) (q_zero p) (q_one p) hε,ha.close hε] with
    η ⟨Q,hQ,h₀,h₁,hq'⟩ ⟨A,hA,ha'⟩
  exact ⟨Q,A,⟨⟨hQ,hA⟩,h₀,h₁⟩,hq',ha'⟩

end
end SmalePugh.Proof.Compress
end

module

public import SmalePugh.Proof.Flow
import Mathlib.Tactic.GCongr

/-!
# Maximal real domain and escape

On bounded sets of paths, the exact secant formula gives a Lipschitz
estimate in the uniform norm. The integral equation passes to that limit
in either state field. On the real axis two bounding trajectories give
the required bound for every intervening trajectory that exists.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof
@[expose] public section

variable {a b : ℝ} {K : Type} [RCLike K]
namespace Arc

theorem secant_bound (A B : Arc a b K) (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r s : K} {x y : Arc a b K}, IVP A B r x → IVP A B s y →
      ‖x‖ ≤ M → ‖y‖ ≤ M → dist x y ≤ dist r s * C := by
  let : Nonempty (uIcc a b) := ⟨initial a b⟩
  let L := ‖A‖ * (M^2+M*M+M^2) + ‖B‖ * (M+M)
  let R := ‖(J : Arc a b K →L[K] Arc a b K)‖ * L
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : K) R).exists_bound_of_continuousOn
    NormedSpace.exp_continuous.continuousOn
  refine ⟨max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro r s x y hx hy hM hN
  have h0 := (norm_nonneg _).trans hM
  have hL : ‖secant A B x y‖ ≤ L := by
    refine (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans ?_)
      ((norm_mul_le _ _).trans ?_))
    · refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add ((norm_pow_le _ _).trans ?_)
          ((norm_mul_le _ _).trans ?_))) ((norm_pow_le _ _).trans ?_))) (norm_nonneg _)
      all_goals gcongr
    · exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
        (add_le_add hM hN)) (norm_nonneg _)
  apply (ContinuousMap.dist_le (mul_nonneg dist_nonneg
    (zero_le_one.trans (le_max_left _ _)))).mpr
  intro t
  have ht : J (secant A B x y) t ∈ Metric.closedBall 0 R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact ((J (secant A B x y)).norm_coe_le_norm t).trans
      (((J : Arc a b K →L[K] Arc a b K).le_opNorm (secant A B x y)).trans (mul_le_mul_of_nonneg_left hL (norm_nonneg _)))
  rw [dist_eq_norm, hx.diff hy, norm_mul, dist_eq_norm]
  exact mul_le_mul_of_nonneg_left ((hC _ ht).trans (le_max_right _ _)) (norm_nonneg _)

/-- Data admitting a full trajectory in a closed ball. -/
def bounded (A B : Arc a b K) (M : ℝ) : Set K :=
  {r | ∃ x, IVP A B r x ∧ ‖x‖ ≤ M}

theorem closed_bounded (A B : Arc a b K) (M : ℝ) : IsClosed (bounded A B M) := by
  apply IsSeqClosed.isClosed
  intro r s hr hs
  choose x hx hm using (show ∀ n, ∃ x, IVP A B (r n) x ∧ ‖x‖ ≤ M from hr)
  obtain ⟨C,hC,hL⟩ := secant_bound A B M
  have hc : CauchySeq x := by
    apply Metric.cauchySeq_iff'.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff'.mp hs.cauchySeq (ε/C) (div_pos hε hC)
    exact ⟨N, fun n hn => (hL (hx n) (hx N) (hm n) (hm N)).trans_lt
      ((lt_div_iff₀ hC).mp (hN n hn))⟩
  obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨y, IVP.of_integral ?_, le_of_tendsto hy.norm (Eventually.of_forall hm)⟩
  have hcont : Continuous (fun z : K × Arc a b K =>
      const a b z.1 + J (law A B z.2)) := by unfold law; fun_prop
  apply tendsto_nhds_unique hy
  exact (hcont.continuousAt.tendsto.comp (hs.prodMk_nhds hy)).congr'
    (Eventually.of_forall fun n => (hx n).integral.symm)

end Arc
open Arc

def boundedDomain (p : Pair) (a M : ℝ) : Set K :=
  bounded (coeff a 1 p.1) (coeff a 1 p.2) M

theorem boundedDomain_subset (p : Pair) (a M : ℝ) :
    (boundedDomain p a M : Set K) ⊆ domain p a := by
  rintro r ⟨x,hx,_⟩
  exact ⟨_, (ivp_iff_solves p).mp hx⟩

theorem mem_boundedDomain {p : Pair} {r : K} {M : ℝ} (hr : r ∈ domain p a)
    (hb : ∀ t ∈ uIcc a 1, ‖path p a r t‖ ≤ M) : r ∈ boundedDomain p a M := by
  have h0 := (norm_nonneg _).trans (hb _ left_mem_uIcc)
  exact ⟨_,ivp_of_solves (path_solves hr), (ContinuousMap.norm_le _ h0).mpr
    (fun t => hb t t.2)⟩

theorem frontier_escape (p : Pair) (a : ℝ) (r : K)
    (hr : r ∈ frontier (domain p a : Set K)) (M : ℝ) :
    ∀ᶠ s in 𝓝[domain p a] r, ∃ t ∈ uIcc a 1, M < ‖path p a s t‖ := by
  rw [(return_open _ _).frontier_eq] at hr
  have hc : IsClosed (boundedDomain p a M : Set K) := closed_bounded _ _ _
  have hn : r ∈ (boundedDomain p a M)ᶜ :=
    fun h => hr.2 (boundedDomain_subset _ _ _ h)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hc.isOpen_compl.mem_nhds hn),
    self_mem_nhdsWithin] with s hs hsd
  by_contra! he
  exact hs (mem_boundedDomain hsd he)

theorem boundaryEscape : Support.BoundaryEscape := by
  intro p a r ha hr M
  simpa only [Real.norm_eq_abs, uIcc_of_le ha.le] using frontier_escape p a r hr M

theorem mono_path {p : Pair} {r s : ℝ} (hr : r ∈ domain p a) (hs : s ∈ domain p a)
    (hrs : r ≤ s) {t : ℝ} (ht : t ∈ uIcc a 1) : path p a r t ≤ path p a s t :=
  hrs.eq_or_lt.elim (fun h => h ▸ le_rfl) fun h => (strict_path_order hr hs h ht).le

theorem interval_domain (p : Pair) (a : ℝ) : OrdConnected (domain p a : Set ℝ) := by
  apply ordConnected_iff.mpr
  intro r hr s hs hrs
  let x := restrict (path_solves hr).2.1
  let y := restrict (path_solves hs).2.1
  let M := max ‖x‖ ‖y‖
  let V : Set ℝ := boundedDomain p a M
  have hV : IsClosed V := closed_bounded _ _ _
  have hb : Icc r s ∩ domain p a ⊆ V := by
    rintro u ⟨⟨hru,hus⟩,hu⟩
    refine mem_boundedDomain hu fun t ht => ?_
    have h1 : ‖path p a r t‖ ≤ M := (x.norm_coe_le_norm ⟨t,ht⟩).trans (le_max_left _ _)
    have h2 : ‖path p a s t‖ ≤ M := (y.norm_coe_le_norm ⟨t,ht⟩).trans (le_max_right _ _)
    rw [Real.norm_eq_abs, abs_le] at h1 h2 ⊢
    exact ⟨h1.1.trans (mono_path hr hu hru ht), (mono_path hu hs hus ht).trans h2.2⟩
  have hsub : Icc r s ⊆ domain p a ∪ Vᶜ := by
    intro u _
    exact (em (u ∈ V)).elim (fun h => Or.inl (boundedDomain_subset p a M h)) Or.inr
  by_contra hn
  obtain ⟨u,hu,hn⟩ := not_subset.mp hn
  obtain ⟨w,hw,hw₁,hw₂⟩ := isPreconnected_Icc (domain p a) Vᶜ (return_open _ _)
    hV.isOpen_compl hsub ⟨r,left_mem_Icc.mpr hrs,hr⟩
    ⟨u,hu,fun h => hn (boundedDomain_subset p a M h)⟩
  exact hw₂ (hb ⟨hw,hw₁⟩)

theorem realOrder : Support.RealOrder := by
  intro p a ha
  refine ⟨interval_domain _ _, ?_, fun _ h => deriv_positive h, (deriv_zero p a).deriv⟩
  intro t ht
  rw [← uIcc_of_le ha.le] at ht
  exact ⟨path_zero _ _ ht, fun _ hr _ hs h => strict_path_order hr hs h ht⟩

end
end SmalePugh.Proof
end

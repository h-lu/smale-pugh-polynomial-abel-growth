module

public import SmalePugh.Proof.Domain

/-!
# Centers, isolation and the signed counts

Connectedness is used on the actual domain. A nonidentity analytic return
has only isolated fixed points on that interval. No assumption about the
number of points accumulating at a boundary is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof
public section

variable {a r : ℝ} {p : Pair}

theorem center_iff_eq : Center p a ↔ closed p a = domain p a := by
  have ha : AnalyticOnNhd ℝ (ret p a) (domain p a) := fun _ h => analytic_ret h
  constructor
  · intro h
    have he : ret p a =ᶠ[𝓝 (0 : ℝ)] id := (eventually_mem_set.mpr h).mono fun _ ht => ht.2
    have hid := ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_id
      (interval_domain _ _).isPreconnected (zero_mem _ _) he
    exact Subset.antisymm (fun _ hx => hx.1) (fun _ hx => ⟨hx,hid hx⟩)
  · intro h
    rw [Center,h]
    exact (return_open _ _).mem_nhds (zero_mem _ _)

theorem center_no_isolated (hc : Center p a) : isolated p a = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro r ⟨hr,ε,hε,hu⟩
  have he := center_iff_eq.mp hc
  have hopen : IsOpen (closed p a) := he.symm ▸ return_open p a
  have hm : (closed p a ∩ Metric.ball r ε) ∈ 𝓝[≠] r :=
    mem_nhdsWithin_of_mem_nhds (inter_mem (hopen.mem_nhds hr) (Metric.ball_mem_nhds r hε))
  obtain ⟨s,⟨hs,hd⟩,hn⟩ := Filter.nonempty_of_mem (inter_mem hm self_mem_nhdsWithin)
  exact hn (hu s hs (by simpa [Metric.mem_ball, Real.dist_eq] using hd))

theorem noncenter_isolated (hn : ¬ Center p a) : isolated p a = closed p a := by
  refine Subset.antisymm (fun _ hx => hx.1) ?_
  intro r hr
  refine ⟨hr, ?_⟩
  have ha : AnalyticOnNhd ℝ (ret p a) (domain p a) := fun _ h => analytic_ret h
  rcases (ha r hr.1).eventually_eq_or_eventually_ne analyticAt_id with he | he
  · have hid := ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_id
      (interval_domain _ _).isPreconnected hr.1 he
    exact (hn (center_iff_eq.mpr (Subset.antisymm (fun _ hx => hx.1)
      (fun _ hx => ⟨hx,hid hx⟩)))).elim
  · obtain ⟨ε,hε,h⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp he)
    refine ⟨ε,hε,fun s hs hd => ?_⟩
    by_contra hne
    exact h (by rwa [Real.dist_eq] : dist s r < ε) hne hs.2

theorem hyperbolic_noncenter (h : Hyperbolic p a r) : ¬ Center p a := by
  rintro hc
  obtain ⟨hr,v,hv,hd⟩ := h
  have he : ret p a =ᶠ[𝓝 r] id := by
    filter_upwards [(return_open p a).mem_nhds hr.1] with s hs
    exact (show s ∈ closed p a from (center_iff_eq.mp hc).symm ▸ hs).2
  exact hv (hd.unique ((hasDerivAt_id r).congr_of_eventuallyEq he))

theorem hyperbolic_isolated (h : Hyperbolic p a r) : r ∈ isolated p a ∧ r ≠ 0 := by
  rw [noncenter_isolated (hyperbolic_noncenter h)]
  refine ⟨h.1, ?_⟩
  rintro rfl
  obtain ⟨_,v,hv,hd⟩ := h
  exact hv (hd.unique (deriv_zero _ _))

theorem nonzero_count (p : Pair) (a : ℝ) :
    (isolated p a \ {0}).encard = signed p a 1 + signed p a (-1) := by
  let A := {r ∈ isolated p a | 0 < 1 * r}
  let B := {r ∈ isolated p a | 0 < -1 * r}
  have hd : Disjoint A B := by
    simp only [A, B, disjoint_left, mem_ofPred_eq, one_mul, neg_mul, neg_pos]
    exact fun _ h k => not_lt_of_ge h.2.le k.2
  have he : isolated p a \ {0} = A ∪ B := by
    ext r
    simp only [Set.mem_sdiff, mem_singleton_iff, mem_union, A, B, mem_ofPred_eq,
      one_mul, neg_mul, neg_pos, ← and_or_left]
    exact and_congr_right fun _ => ne_iff_lt_or_gt.trans or_comm
  rw [he]
  exact encard_union_eq hd

theorem count_decomposition (p : Pair) (a : ℝ) :
    count p a = signed p a 1 + signed p a (-1) +
      (open Classical in if Center p a then 0 else 1) := by
  classical
  rw [← nonzero_count, count]
  split
  · rename_i h
    simp [center_no_isolated h]
  · rename_i h
    exact (encard_sdiff_singleton_add_one
      (show (0 : ℝ) ∈ isolated p a by rw [noncenter_isolated h]; exact closed_zero p a)).symm

theorem identityDichotomy : Support.IdentityDichotomy := by
  intro p a _
  refine ⟨center_iff_eq, ?_, ?_, fun _ h => hyperbolic_isolated h, count_decomposition _ _⟩
  · intro h
    exact ⟨center_no_isolated h, by simp [count, center_no_isolated h]⟩
  · intro h
    exact ⟨noncenter_isolated h, by rw [noncenter_isolated h]; exact closed_zero _ _⟩

end
end SmalePugh.Proof
end

module

public import SmalePugh.Proof.Chart

/-!
# Analyticity at every admissible initial value

The regular expression for the quotient follows from factoring the whole
trajectory by its initial value. This gives the prescribed integral at zero
without having to choose a punctured neighborhood of the other parameters.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace SmalePugh.Proof
@[expose] public section
variable {K : Type} [RCLike K] {p : Pair} {a : ℝ} {r : K}

namespace Arc
variable {x : Arc a 1 K}

theorem IVP.path_eq (h : IVP (coeff a 1 p.1) (coeff a 1 p.2) r x)
    (t : uIcc a 1) : x t = path p a r t :=
  (out_mem x t.2).symm.trans (eq_path ((ivp_iff_solves p).mp h) t.2)

theorem IVP.ret_eq (h : IVP (coeff a 1 p.1) (coeff a 1 p.2) r x) :
    x (final a 1) = ret p a r := h.path_eq _

theorem IVP.deflated_eq (h : IVP (coeff a 1 p.1) (coeff a 1 p.2) r x) :
    quotient (coeff a 1 p.1) (coeff a 1 p.2) x = deflated p a r := by
  unfold deflated
  by_cases hr : r = 0
  · subst r
    rw [ite_eq_left rfl, h.unique (ivp_zero _ _), quotient_zero, J_coeff]
  · rw [ite_eq_right hr, eq_div_iff (pow_ne_zero 2 hr), SmalePugh.displacement, ← h.ret_eq,
      h.displacement, mul_comm]

theorem IVP.multiplier (h : IVP (coeff a 1 p.1) (coeff a 1 p.2) r x) :
    J (3*coeff a 1 p.1*x^2 + 2*coeff a 1 p.2*x) (final a 1) =
    ∫ t in a..1, 3 * algebraMap ℝ K (p.1.eval t) * path p a r t ^ 2 +
        2 * algebraMap ℝ K (p.2.eval t) * path p a r t := by
  apply J_eq _ (f := fun t => 3 * algebraMap ℝ K (p.1.eval t) * path p a r t ^ 2 +
        2 * algebraMap ℝ K (p.2.eval t) * path p a r t)
  intro t
  have h3 : (3 : Arc a 1 K) t = 3 := map_ofNat (ContinuousMap.evalAlgHom K K t) 3
  have h2 : (2 : Arc a 1 K) t = 2 := map_ofNat (ContinuousMap.evalAlgHom K K t) 2
  simp [h.path_eq, h3, h2]

end Arc
open Arc

theorem trajectory_chart (hr : r ∈ domain p a) :
    ∃ u : K → Arc a 1 K, AnalyticAt K u r ∧
      ∀ᶠ s in 𝓝 r, IVP (coeff a 1 p.1) (coeff a 1 p.2) s (u s) := by
  obtain ⟨u,hu,_,hs⟩ := analytic_ivp (p := r) analyticAt_const analyticAt_const
    analyticAt_id (ivp_of_solves (path_solves hr))
  exact ⟨u,hu,hs⟩

theorem return_open (p : Pair) (a : ℝ) : IsOpen (domain p a : Set K) := by
  rw [isOpen_iff_mem_nhds]
  intro r hr
  obtain ⟨u,_,hu⟩ := trajectory_chart hr
  exact hu.mono fun s hs => ⟨_, (ivp_iff_solves p).mp hs⟩

theorem analytic_path (hr : r ∈ domain p a) {t : ℝ} (ht : t ∈ uIcc a 1) :
    AnalyticAt K (fun s => path p a s t) r := by
  obtain ⟨u,hu,hq⟩ := trajectory_chart hr
  exact (((ContinuousMap.evalCLM K (M := K) (⟨t,ht⟩ : uIcc a 1)).analyticAt _).comp hu).congr
    (hq.mono fun _ h => h.path_eq ⟨t,ht⟩)

theorem analytic_ret (hr : r ∈ domain p a) : AnalyticAt K (ret p a) r :=
  analytic_path hr right_mem_uIcc

theorem analytic_deflated (hr : r ∈ domain p a) : AnalyticAt K (deflated p a) r := by
  obtain ⟨u,hu,hq⟩ := trajectory_chart hr
  exact (analytic_quotient (A := fun _ => coeff a 1 p.1) (B := fun _ => coeff a 1 p.2)
    analyticAt_const analyticAt_const hu).congr (hq.mono fun _ h => h.deflated_eq)

theorem near_path (hr : r ∈ domain p a) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝 r, s ∈ domain p a ∧ ∀ t ∈ uIcc a 1,
      ‖path p a s t - path p a r t‖ < ε := by
  obtain ⟨u,hu,hq⟩ := trajectory_chart hr
  filter_upwards [hq, hu.continuousAt (Metric.ball_mem_nhds _ hε)] with s h hd
  refine ⟨⟨_,(ivp_iff_solves p).mp h⟩, ?_⟩
  intro t ht
  rw [← h.path_eq ⟨t,ht⟩, ← hq.self_of_nhds.path_eq ⟨t,ht⟩, ← dist_eq_norm]
  exact (ContinuousMap.dist_apply_le_dist _).trans_lt hd

theorem ret_derivative (hr : r ∈ domain p a) :
    HasDerivAt (ret p a) (NormedSpace.exp (∫ t in a..1,
        3 * algebraMap ℝ K (p.1.eval t) * path p a r t ^ 2 +
        2 * algebraMap ℝ K (p.2.eval t) * path p a r t)) r := by
  obtain ⟨u,hu,hq⟩ := trajectory_chart hr
  rw [← hq.self_of_nhds.multiplier]
  exact (endpoint_derivative hu.continuousAt hq (final a 1)).congr_of_eventuallyEq
    (hq.mono fun _ h => h.ret_eq.symm)

theorem analyticFlow : Support.AnalyticFlow := by
  intro 𝕂 _ p a ha
  refine ⟨zero_mem _ _, return_open _ _, fun _ hr => analytic_ret hr,
    fun _ hr => analytic_deflated hr, ?_⟩
  intro r hr
  have he : uIcc a 1 = Icc a 1 := uIcc_of_le ha.le
  refine ⟨path_solves hr, fun x hx => ⟨eq_return hx, he ▸ eq_path hx⟩,
    fun t ht => analytic_path hr (he.symm ▸ ht), ?_, ret_derivative hr⟩
  intro ε hε
  simpa only [he] using near_path hr hε

theorem deriv_positive {x : ℝ} (hx : x ∈ domain p a) : 0 < deriv (ret p a) x := by
  rw [(ret_derivative hx).deriv, ← Real.exp_eq_exp_ℝ]
  exact Real.exp_pos _

theorem deriv_zero (p : Pair) (a : ℝ) : HasDerivAt (ret p a) 1 (0 : K) := by
  have h := ret_derivative (zero_mem (K := K) p a)
  have he : (∫ t in a..1, 3 * algebraMap ℝ K (p.1.eval t) * path p a (0 : K) t ^ 2 +
        2 * algebraMap ℝ K (p.2.eval t) * path p a (0 : K) t) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : K)) (fun t ht => by
      simp [path_zero p a ht])]
    simp
  rwa [he, NormedSpace.exp_zero] at h

end
end SmalePugh.Proof
end

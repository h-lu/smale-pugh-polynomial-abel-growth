module

public import SmalePugh.Proof.SquareEquation
import Mathlib.Tactic.Linarith

/-!
# Uniform convergence of reciprocal squares on the full time interval
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Cub
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Polynomial

theorem asTrace_zero : asTrace 0 = 0 := by
  ext t; simp [asTrace]

theorem trace_coeff_continuous : Continuous (fun x : Col => asTrace (cubic x)) :=
  continuous_iff_continuousAt.mpr fun v =>
    (analytic_coeff (K := ℝ) (-1) 1 (v := id) (p := v) analyticAt_id).continuousAt

theorem trace_pair_limit {p : ℕ → Pair} {q : Pair}
    (hp : ∀ i, DegreeLE (p i) 3) (hq : DegreeLE q 3)
    (hc : Tendsto (fun i => vec (p i)) atTop (𝓝 (vec q))) :
    Tendsto (fun i => asTrace (p i).1) atTop (𝓝 (asTrace q.1)) ∧
    Tendsto (fun i => asTrace (p i).2) atTop (𝓝 (asTrace q.2)) := by
  have ha : Continuous (fun v : Cubics => (asTrace (pair v).1,asTrace (pair v).2)) :=
    (trace_coeff_continuous.comp continuous_fst).prodMk
      (trace_coeff_continuous.comp continuous_snd)
  have hh := (ha.tendsto _).comp hc
  simp only [Function.comp_def,pair_vec hq,pair_vec (hp _)] at hh
  exact ⟨hh.fst_nhds,hh.snd_nhds⟩

def radicand (z : ℝ) (Q : Polynomial ℝ) : Trace :=
  constant z + Arc.J ((-2:Trace)*asTrace Q.derivative)

theorem radicand_apply {Q : Polynomial ℝ} (he : Moments.ends (-1) Q) (z : ℝ) (t : segment) :
    radicand z Q t = z-2*Q.eval t.val := by
  have hj : Arc.J ((-2:Trace)*asTrace Q.derivative) t =
      ∫ v in (-1:ℝ)..t.val, (-2)*Q.derivative.eval v := by
    apply Arc.J_eq
    intro v
    rw [ContinuousMap.mul_apply,ContinuousMap.neg_apply,show (2:Trace) = 1+1 by norm_num]
    change -(1+1 : ℝ)*Q.derivative.eval v.val = _
    ring
  rw [radicand,ContinuousMap.add_apply,constant,Arc.const_apply,hj,
    intervalIntegral.integral_const_mul,integral_derivative,he.1]; ring

theorem recArc_square_limit {p : ℕ → Pair} {r : ℕ → ℝ} {Q : Polynomial ℝ} {z : ℝ}
    (hp : ∀ i, DegreeLE (p i) 3) (hQ : Q.natDegree ≤ 4)
    (hr : ∀ i, r i ∈ closed (p i) (-1)) (hn : ∀ i, r i ≠ 0)
    (hv : Tendsto (fun i => vec (p i)) atTop (𝓝 (vec (Q.derivative,0))))
    (hz : Tendsto (fun i => (r i)⁻¹ ^ 2) atTop (𝓝 z)) :
    Tendsto (fun i => recArc (hr i) (hn i)^2) atTop (𝓝 (radicand z Q)) := by
  have hd : DegreeLE (Q.derivative,0) 3 :=
    ⟨Q.natDegree_derivative_le.trans (by omega),by simp⟩
  obtain ⟨ha,hb⟩ := trace_pair_limit hp hd hv
  have h₁ := ((Arc.const (-1) 1 : ℝ →L[ℝ] Trace).continuous.tendsto z).comp hz
  have h₂ := ((Arc.J : Trace →L[ℝ] Trace).continuous.tendsto _).comp
    ((tendsto_const_nhds (x := (-2:Trace))).mul ha)
  have h₃ : Tendsto (fun i => (-2:Trace)*asTrace (p i).2) atTop (𝓝 0) := by
    simpa only [asTrace_zero,mul_zero] using (tendsto_const_nhds (x := (-2:Trace))).mul hb
  exact trace_limit (h₁.add h₂) h₃ (fun _ => square_integral _ _)

theorem trace_uniform {f : ℕ → Trace} {g : Trace} (h : Tendsto f atTop (𝓝 g)) (ε : ℝ)
    (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ t : segment, |f n t - g t| < ε := by
  filter_upwards [h.eventually (Metric.ball_mem_nhds _ hε)] with n hn t
  rw [dist_eq_norm] at hn
  exact ((f n-g).norm_coe_le_norm t).trans_lt hn

end
end SmalePugh.Proof.Cub
end

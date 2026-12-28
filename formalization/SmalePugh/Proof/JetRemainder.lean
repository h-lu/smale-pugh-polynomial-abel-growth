module

public import SmalePugh.Proof.JetTransport
import Mathlib.Tactic.Linarith

/-!
# The integral remainder along the genuine backward trajectory
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Inverse
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Arc
variable {p : Pair} {t : ℝ} {z : ℂ}

def polyJ (p : Pair) (t : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (n+2), (jet p j t : ℂ)*z^j

def polyI (p : Pair) (n : ℕ) (z : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (n+1), (jet p (j+2) 1 : ℂ)*z^j

def rem (p : Pair) (n : ℕ) (x : Trace t) : ℂ :=
  let f := E (Arc.J (coeff t (-1) p.1*x^2 + coeff t (-1) p.2*x))
  Arc.J (f^(n+2)*error p x n) (final t (-1))

theorem analytic_rem {u : ℂ → Trace t} (hu : AnalyticAt ℂ u z) (p : Pair) (n : ℕ) :
    AnalyticAt ℂ (fun w => rem p n (u w)) z := by
  have he : AnalyticAt ℂ (fun w => error p (u w) n) z :=
    analyticAt_const.add (analyticAt_const.mul hu)
  have hf : AnalyticAt ℂ (fun w => E (Arc.J (coeff t (-1) p.1*(u w)^2 +
      coeff t (-1) p.2*(u w)))) z :=
    analytic_E ((Arc.J.analyticAt _).comp
      (((analyticAt_const (v := coeff (K := ℂ) t (-1) p.1)).mul (hu.pow 2)).add
        ((analyticAt_const (v := coeff (K := ℂ) t (-1) p.2)).mul hu)))
  exact ((ContinuousMap.evalCLM ℂ (final t (-1))).analyticAt _).comp
    ((Arc.J.analyticAt _).comp ((hf.pow (n+2)).mul he))

theorem approx_final (x : Trace t) (p : Pair) (n : ℕ) :
    approx p x n (final t (-1)) = x (final t (-1)) := by
  induction n with
  | zero => simp [approx,c,Finset.sum_range_succ,jet]
  | succ n ih =>
    rw [show approx p x (n+1) = approx p x n + c p t (n+2)*x^(n+2) from
      Finset.sum_range_succ _ _, ContinuousMap.add_apply,ih,ContinuousMap.mul_apply]
    have he : c p t (n+2) (final t (-1)) = 0 := by
      change (jet p (n+2) (-1) : ℂ) = 0
      rw [jet_integral,intervalIntegral.integral_same,Complex.ofReal_zero]
    rw [he,zero_mul,add_zero]

theorem approx_initial (x : Trace t) (p : Pair) (n : ℕ) :
    approx p x n (initial t (-1)) = polyJ p t n (x (initial t (-1))) := by
  simp only [approx,polyJ,ContinuousMap.sum_apply,ContinuousMap.mul_apply,ContinuousMap.pow_apply]
  rfl

theorem exact_remainder {x : Trace t}
    (hx : IVP (coeff t (-1) p.1) (coeff t (-1) p.2) z x) (n : ℕ) :
    Support.Cubic.J p t z - polyJ p t n z = z^(n+2)*rem p n x := by
  have hi := (rate_approx hx n).integral (final t (-1))
  rw [approx_final,approx_initial,hx.1,hx.J_eq] at hi
  let f := E (Arc.J (coeff t (-1) p.1*x^2 + coeff t (-1) p.2*x))
  have he : x^(n+2)*error p x n = z^(n+2) • (f^(n+2)*error p x n) := by
    have hp : x^(n+2) = (const t (-1) z * f)^(n+2) := congrArg (·^(n+2)) hx.factor
    rw [hp,mul_pow]
    ext u
    simp only [ContinuousMap.mul_apply,ContinuousMap.pow_apply,ContinuousMap.smul_apply,
      const_apply,smul_eq_mul,mul_assoc]
  rw [he,map_smul,ContinuousMap.smul_apply,smul_eq_mul] at hi
  exact hi.symm

theorem J_expansion (p : Pair) (t : ℝ) (n : ℕ) :
    ∃ R : ℂ → ℂ, AnalyticAt ℂ R 0 ∧ ∀ᶠ z in 𝓝 (0:ℂ),
      Support.Cubic.J p t z - polyJ p t n z = z^(n+2)*R z := by
  obtain ⟨u,hu,hs⟩ := backward_chart (backward_zero p t)
  exact ⟨_,analytic_rem hu p n,hs.mono fun _ hx => exact_remainder hx n⟩

theorem poly_relation (p : Pair) (n : ℕ) (z : ℂ) :
    polyJ p 1 (n+1) z = z + z^2 * polyI p n z := by
  rw [polyJ,show n+1+2 = 2+(n+1) by omega,Finset.sum_range_add,polyI,Finset.mul_sum]
  congr 1
  · simp [Finset.sum_range_succ,jet]
  exact Finset.sum_congr rfl fun i _ => by rw [add_comm 2 i,pow_add]; ring

theorem I_expansion (p : Pair) (n : ℕ) :
    ∃ R : ℂ → ℂ, AnalyticAt ℂ R 0 ∧ ∀ᶠ z in 𝓝 (0:ℂ), I p z - polyI p n z = z^(n+1)*R z := by
  obtain ⟨R,hR,h⟩ := J_expansion p 1 (n+1)
  refine ⟨R,hR,?_⟩
  have ha : AnalyticAt ℂ (polyI p n) 0 :=
    by unfold polyI; apply Finset.analyticAt_fun_sum; intro j _; exact analyticAt_const.mul (analyticAt_id.pow j)
  have he : ∀ᶠ z in 𝓝[≠] (0:ℂ), I p z - polyI p n z = z^(n+1)*R z := by
    filter_upwards [self_mem_nhdsWithin,h.filter_mono nhdsWithin_le_nhds] with z hz h'
    rw [J_factor,poly_relation,add_sub_add_left_eq_sub,← mul_sub,add_comm (n+1) 2,pow_add,
      mul_assoc] at h'
    exact mul_left_cancel₀ (pow_ne_zero 2 hz) h'
  rw [eventually_nhdsWithin_iff] at he
  have h₀ := tendsto_nhds_unique_of_eventuallyEq
    (((analytic_I (backward_zero p 1)).continuousAt.sub ha.continuousAt).continuousWithinAt
      (s := {0}ᶜ)).tendsto
    (((continuousAt_id.pow (n+1)).mul hR.continuousAt).continuousWithinAt (s := {0}ᶜ)).tendsto
    (eventually_nhdsWithin_iff.mpr he)
  filter_upwards [he] with z hz
  by_cases hn : z = 0
  · subst z; exact h₀
  exact hz hn

end
end SmalePugh.Proof.Inverse
end

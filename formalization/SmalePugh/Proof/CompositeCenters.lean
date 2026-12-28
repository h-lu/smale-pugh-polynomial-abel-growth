module

public import SmalePugh.Proof.ChartPolar
import Mathlib.Tactic.Linarith

/-!
# Centers obtained by a common scalar change of the time variable
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Cub
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Polynomial

open Inverse
variable {p : Pair}

theorem order_at_origin (p : Pair) :
    analyticOrderAt (I p) 0 = analyticOrderAt (D p) 0 := by
  rw [inverse_order (zero_mem _ _) (backward_zero _ _)]
  simpa using order_real (show (0:ℝ) ∈ realDomain p from zero_mem _ _)

theorem germ_center : Center p (-1) ↔ analyticOrderAt (I p) 0 = ⊤ := by
  rw [order_at_origin]
  refine ⟨fun hc => ?_,fun he => by_contra fun hn => order_zero_finite hn he⟩
  have hu : analyticOrderAt (displacement p (-1) : ℝ → ℝ) 0 = ⊤ :=
    analyticOrderAt_eq_top.mpr (show ∀ᶠ r in 𝓝 (0:ℝ), displacement p (-1) r = 0 from
      (eventually_mem_set.mpr hc).mono fun _ hr => sub_eq_zero.mpr hr.2)
  rw [displacement_order (zero_mem _ _),ite_eq_left rfl] at hu
  by_contra hn
  obtain ⟨n,h⟩ := ENat.ne_top_iff_exists.mp hn
  change 2 + analyticOrderAt (D p) 0 = ⊤ at hu
  rw [← h] at hu
  exact (ENat.natCast_ne_top (2+n)) (by push_cast; exact hu)

theorem center_by_jets (h : ∀ j : ℕ, jet p (j+2) 1 = 0) : Center p (-1) := by
  by_contra hn
  have ho : analyticOrderAt (I p) 0 ≠ ⊤ := by rw [order_at_origin]; exact order_zero_finite hn
  obtain ⟨n,he⟩ := ENat.ne_top_iff_exists.mp ho
  have hd := ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (analytic_I (backward_zero p 1))).mp
    he.symm).2
  have ht := tay_I p n
  rw [tay,h,Complex.ofReal_zero,div_eq_zero_iff] at ht
  exact hd (ht.resolve_right (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))

theorem realize_jet {j : ℕ} {g : ℝ → ℝ} (h₀ : g (-1) = 0)
    (hd : ∀ t : ℝ, HasDerivAt g (-force p j t) t) : jet p (j+2) = g := by
  funext t
  rw [jet_integral,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hd s) ((continuous_force p j).neg.intervalIntegrable _ _),h₀,sub_zero]

theorem composite_jets {R D A B : ℝ → ℝ}
    (hd : ∀ t, HasDerivAt R (D t) t) (ha : Continuous A) (hb : Continuous B)
    (he : ∀ t, p.1.eval t = D t*A (R t) ∧ p.2.eval t = D t*B (R t)) (j : ℕ) :
    ∃ f : ℝ → ℝ, Continuous f ∧ ∀ t, jet p j t = f (R t) := by
  induction j using Nat.twoStepInduction with
  | zero => exact ⟨fun _ => 0,continuous_const,fun _ => rfl⟩
  | one => exact ⟨fun _ => 1,continuous_const,fun _ => rfl⟩
  | more j h h' =>
    obtain ⟨g,hg,eg⟩ := h
    obtain ⟨u,hu,eu⟩ := h'
    let F := fun s => -((j+1:ℝ)*B s*u s + j*A s*g s)
    have hc : Continuous F := by unfold F; fun_prop
    let f := fun v => ∫ s in R (-1)..v, F s
    have hf (v : ℝ) : HasDerivAt f (F v) v :=
      intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
        hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
    refine ⟨f,continuous_iff_continuousAt.mpr fun v => (hf v).continuousAt,?_⟩
    apply congrFun (realize_jet (p := p) (j := j) (g := f ∘ R)
      (intervalIntegral.integral_same) ?_)
    intro t
    rw [force,eg,eu,(he t).1,(he t).2]
    convert (hf (R t)).comp t (hd t) using 1
    unfold F
    ring

theorem composite_center {R D A B : ℝ → ℝ}
    (hd : ∀ t, HasDerivAt R (D t) t) (ha : Continuous A) (hb : Continuous B)
    (he : ∀ t, p.1.eval t = D t*A (R t) ∧ p.2.eval t = D t*B (R t))
    (hends : R (-1) = R 1) : Center p (-1) := by
  apply center_by_jets
  intro j
  obtain ⟨f,_,he⟩ := composite_jets hd ha hb he (j+2)
  rw [he,← hends,← he,jet_integral,intervalIntegral.integral_same]

theorem proportional {R : Polynomial ℝ} (hr : Moments.ends (-1) R) (m n : ℝ) :
    Center (fromPQ (C m*R) (C n*R) 0 0) (-1) := by
  apply composite_center (fun t => R.hasDerivAt t) (continuous_const (y := n))
    (continuous_const (y := m)) _ (hr.1.trans hr.2.symm)
  intro t
  simp [fromPQ,mul_comm]

end
end SmalePugh.Proof.Cub
end

module

public import SmalePugh.Proof.MatchedKernels
import Mathlib.Tactic.Linarith

/-!
# Real analytic zero counts on a compact interval with moving parameters
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Match
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open scoped unitInterval ContDiff
open Polynomial


variable {f g : ℝ → ℝ} {S : Set ℝ} {a : ℝ}

theorem nonvanishing_nth (ha : AnalyticOnNhd ℝ f S) (hs : OrdConnected S)
    (n : ℕ) (hn : ∀ x ∈ S, iteratedDeriv n f x ≠ 0) :
    zeros f S ≤ n := by
  induction n generalizing f with
  | zero =>
    simp only [iteratedDeriv_zero] at hn
    rw [zeros_eq_zero hn,Nat.cast_zero]
  | succ n ih =>
    rw [Nat.cast_add,Nat.cast_one]
    simp only [iteratedDeriv_succ'] at hn
    exact (rolle_mass ha hs).trans (add_le_add (ih ha.deriv hn) le_rfl)

theorem identity_right (hf : AnalyticAt ℝ f a) (hg : AnalyticAt ℝ g a)
    (he : ∀ x > a, f x = g x) : f =ᶠ[𝓝 a] g := by
  rcases hf.eventually_eq_or_eventually_ne hg with h|h
  · exact h
  have hh := h.filter_mono (show 𝓝[>] a ≤ 𝓝[≠] a from
    nhdsWithin_mono _ (fun _ hx => (show a < _ from hx).ne'))
  obtain ⟨x,hx,hne⟩ := (eventually_mem_nhdsWithin.and hh).exists
  exact (hne (he x hx)).elim

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {p : P} {F : P → ℝ → ℝ}

theorem stable_real (hc : IsCompact S)
    (ha : ∀ x ∈ S, AnalyticAt ℝ (Function.uncurry F) (p,x)) :
    ∀ᶠ q in 𝓝 p, zeros (F q) S ≤ zeros (F p) S := by
  apply zeros_compact hc
  intro x hx
  by_cases h : analyticOrderAt (F p) x = ⊤
  · exact ⟨univ,univ_mem,by rw [h]; exact Eventually.of_forall fun _ => le_top⟩
  obtain ⟨n,hn⟩ := ENat.ne_top_iff_exists.mp h
  have h₀ := ha x hx
  have h₁ := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero h₀.curry_right).mp hn.symm
  have h₂ := (analytic_param_nth h₀ n).continuousAt.eventually_ne h₁.2
  obtain ⟨U,hU,V,hV,h⟩ := mem_nhds_prod_iff.mp (h₀.eventually_analyticAt.and h₂)
  obtain ⟨⟨b,c⟩,hbc,hsub⟩ := (nhds_basis_Ioo x).mem_iff.mp hV
  refine ⟨Ioo b c,Ioo_mem_nhds hbc.1 hbc.2,?_⟩
  filter_upwards [hU] with q hq
  rw [← hn]
  exact nonvanishing_nth (fun y hy =>
    (h (show (q,y) ∈ U ×ˢ V from ⟨hq,hsub hy⟩)).1.curry_right)
    ordConnected_Ioo n (fun y hy => (h (show (q,y) ∈ U ×ˢ V from ⟨hq,hsub hy⟩)).2)

theorem analytic_uniform (hc : IsCompact S)
    (ha : ∀ x ∈ S, AnalyticAt ℝ (Function.uncurry F) (p,x)) :
    ∀ᶠ q in 𝓝 p, AnalyticOnNhd ℝ (F q) S :=
  compact_uniform hc (P := fun q y => AnalyticAt ℝ (F q) y)
    (fun x hx => (ha x hx).eventually_analyticAt.mono fun _ h => h.curry_right)

omit [NormedSpace ℝ P] in
theorem zero_free_uniform (hc : IsCompact S)
    (ha : ∀ x ∈ S, ContinuousAt (Function.uncurry F) (p,x))
    (he : ∀ x ∈ S, F p x ≠ 0) :
    ∀ᶠ q in 𝓝 p, ∀ x ∈ S, F q x ≠ 0 :=
  compact_uniform hc (fun x hx => (ha x hx).eventually_ne (he x hx))

end
end SmalePugh.Proof.Match
end

module

public import SmalePugh.Proof.IntervalRoots
public import SmalePugh.Proof.Parameters
import Mathlib.Tactic.Linarith

/-!
# Analytic inverse shots from an arbitrary time back to the left endpoint
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section


variable {K : Type} [RCLike K] {p : Pair} {a b : ℝ} {r : K} {x : ℝ → K}
  {z : ℂ} {t : ℝ}

theorem reverse_solves (h : Solves p a b r x) : Solves p b a (x b) x := by
  rw [Solves,uIcc_comm]
  exact ⟨rfl,h.2⟩

theorem left_value {x : ℝ → ℂ} (h : Solves p t (-1) z x) : x (-1) = J p t z := by
  have hn : (backward p t z).Nonempty := ⟨x,h⟩
  rw [J,dite_eq_left hn]
  exact pathUniqueness ℂ p t (-1) z x _ h hn.choose_spec right_mem_uIcc

theorem backward_zero (p : Pair) (t : ℝ) : (backward p t 0).Nonempty :=
  ⟨fun _ => 0,solves_zero (K := ℂ) p t (-1)⟩

theorem J_zero (p : Pair) (t : ℝ) : J p t 0 = 0 := (left_value (solves_zero p t (-1))).symm

theorem backward_return (h : z ∈ domain p (-1)) :
    (backward p 1 (ret p (-1) z)).Nonempty ∧ J p 1 (ret p (-1) z) = z := by
  have hv := reverse_solves (path_solves h)
  exact ⟨⟨_,hv⟩,(left_value hv).symm.trans (path_initial h)⟩

theorem J_closed (h : (backward p 1 z).Nonempty) :
    J p 1 z ∈ domain p (-1) ∧ ret p (-1) (J p 1 z) = z := by
  obtain ⟨x,hx⟩ := h
  have hs : Solves p 1 (-1) z x := hx
  rw [← left_value hs]
  exact ⟨⟨_,reverse_solves hs⟩,(eq_return (reverse_solves hs)).symm.trans hs.1⟩

theorem backward_chart (h : (backward p t z).Nonempty) :
    ∃ u : ℂ → Arc t (-1) ℂ, AnalyticAt ℂ u z ∧
      ∀ᶠ w in 𝓝 z, Arc.IVP (Arc.coeff t (-1) p.1) (Arc.coeff t (-1) p.2) w (u w) := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨u,hu,_,hv⟩ := Arc.analytic_ivp (p := z) analyticAt_const analyticAt_const
    analyticAt_id (Arc.ivp_of_solves (show Solves p t (-1) z x from hx))
  exact ⟨u,hu,hv⟩

namespace Arc.IVP

theorem J_eq {x : Arc t (-1) ℂ}
    (h : IVP (coeff t (-1) p.1) (coeff t (-1) p.2) z x) :
    x (final t (-1)) = Support.Cubic.J p t z :=
  (out_final x).symm.trans (left_value ((ivp_iff_solves _).mp h))

theorem I_eq {x : Arc 1 (-1) ℂ}
    (h : IVP (coeff 1 (-1) p.1) (coeff 1 (-1) p.2) z x) :
    quotient (coeff 1 (-1) p.1) (coeff 1 (-1) p.2) x = I p z := by
  by_cases hz : z = 0
  · subst z
    rw [I,ite_eq_left rfl,h.unique (ivp_zero _ _),quotient_zero,J_coeff,
      intervalIntegral.integral_symm,mean]
    simp
    ring
  rw [I,ite_eq_right hz,eq_div_iff (pow_ne_zero _ hz),← h.J_eq,h.displacement,mul_comm]

end Arc.IVP

theorem analytic_J (h : (backward p t z).Nonempty) : AnalyticAt ℂ (J p t) z := by
  obtain ⟨u,hu,hv⟩ := backward_chart h
  exact (((ContinuousMap.evalCLM ℂ (M := ℂ) (Arc.final t (-1))).analyticAt _).comp hu).congr
    (hv.mono fun _ hw => hw.J_eq)

theorem analytic_I (h : (backward p 1 z).Nonempty) : AnalyticAt ℂ (I p) z := by
  obtain ⟨u,hu,hv⟩ := backward_chart h
  exact (Arc.analytic_quotient (A := fun _ => Arc.coeff 1 (-1) p.1)
    (B := fun _ => Arc.coeff 1 (-1) p.2) analyticAt_const analyticAt_const hu).congr
    (hv.mono fun _ hw => hw.I_eq)

theorem J_factor (p : Pair) (z : ℂ) : J p 1 z = z + z^2 * I p z := by
  by_cases hz : z = 0
  · simp [hz,J_zero]
  rw [I,ite_eq_right hz,mul_div_cancel₀ _ (pow_ne_zero _ hz),add_sub_cancel]

end
end SmalePugh.Proof
end

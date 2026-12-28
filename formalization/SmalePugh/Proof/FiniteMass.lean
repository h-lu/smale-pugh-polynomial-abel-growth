module

public import SmalePugh.Proof.Extension
import Mathlib.Tactic.Linarith

/-!
# Compactness, analytic isolation and finite mass
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section


variable {K : Type} [RCLike K] {f : K → K} {S : Set K} {x : K}

theorem punctured_nonzero (h : AnalyticAt K f x) (hn : analyticOrderAt f x ≠ ⊤) :
    ∀ᶠ z in 𝓝[≠] x, f z ≠ 0 :=
  h.eventually_eq_zero_or_eventually_ne_zero.resolve_left (mt analyticOrderAt_eq_top.mpr hn)

theorem roots_finite (hc : IsCompact S) (hf : AnalyticOnNhd K f S)
    (ho : ∀ z ∈ S, analyticOrderAt f z ≠ ⊤) : {z ∈ S | f z = 0}.Finite := by
  have h : {z | f z ≠ 0} ∈ codiscreteWithin S := by
    rw [mem_codiscreteWithin]
    intro z hz
    rw [disjoint_principal_right]
    exact (punctured_nonzero (hf z hz) (ho z hz)).mono fun _ h₁ h₂ => h₂.2 h₁
  exact (hc.finite_sdiff_of_mem_codiscreteWithin h).subset (fun _ hz => ⟨hz.1,not_not.mpr hz.2⟩)

theorem zeros_finite (hc : IsCompact S) (hf : AnalyticOnNhd K f S)
    (ho : ∀ z ∈ S, analyticOrderAt f z ≠ ⊤) : zeros f S < ⊤ := by
  rw [zeros_roots]
  let := (roots_finite hc hf ho).fintype
  have he : zeros f {z ∈ S | f z = 0} =
      ↑(∑ z : {z ∈ S | f z = 0}, analyticOrderNatAt f z) := by
    rw [zeros,tsum_fintype,Nat.cast_sum]
    exact Finset.sum_congr rfl fun z _ => (Nat.cast_analyticOrderNatAt (ho z z.2.1)).symm
  rw [he]
  exact ENat.natCast_lt_top _

theorem zeros_finite_of_order (hc : IsCompact S) (hp : IsPreconnected S)
    (hf : AnalyticOnNhd K f S) (hx : x ∈ S) (ho : analyticOrderAt f x ≠ ⊤) :
    zeros f S < ⊤ :=
  zeros_finite hc hf (fun _ hz => hf.analyticOrderAt_ne_top_of_isPreconnected hp hx hz ho)

theorem zeros_finite_of_nonzero (hc : IsCompact S) (hp : IsPreconnected S)
    (hf : AnalyticOnNhd K f S) (hx : x ∈ S) (ho : f x ≠ 0) : zeros f S < ⊤ :=
  zeros_finite_of_order hc hp hf hx (by rw [(hf x hx).analyticOrderAt_eq_zero.mpr ho]; simp)

theorem order_zero_finite {p : Pair} (hn : ¬ Center p (-1)) :
    analyticOrderAt (D p) 0 ≠ ⊤ := by
  intro h
  apply hn
  show ∀ᶠ r in 𝓝 (0:ℝ), r ∈ closed p (-1)
  filter_upwards [(return_open p (-1)).eventually_mem (zero_mem p (-1)),
    analyticOrderAt_eq_top.mp h] with r hr he
  refine ⟨hr,sub_eq_zero.mp ?_⟩
  rw [← show displacement p (-1) r = ret p (-1) r - r from rfl,displacement_factor]
  change r ^ 2 * D p r = 0
  rw [he,mul_zero]

theorem disc_finite {p : Pair} {ρ : ℝ} (hρ : 0 ≤ ρ) (h : Extension p ρ)
    (hn : ¬ Center p (-1)) : zeros (DC p) (disc ρ) < ⊤ := by
  have ha : AnalyticOnNhd ℂ (DC p) (disc ρ) :=
    fun _ hz => analytic_deflated (extension_disc h hz)
  apply zeros_finite_of_order (isCompact_closedBall _ _) (convex_closedBall _ _).isPreconnected
    ha (Metric.mem_closedBall_self hρ)
  simpa using (order_real (show (0:ℝ) ∈ realDomain p from zero_mem _ _)).symm ▸
    order_zero_finite hn

end
end SmalePugh.Proof
end

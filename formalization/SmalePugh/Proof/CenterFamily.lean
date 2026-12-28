module

public import SmalePugh.Proof.FamilyDifference
import Mathlib.Tactic.Linarith

/-!
# Vanishing on families of centers and division through a parameter hyperplane
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section


variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {p : P}

open Metric

theorem uniform_zero {F : P → ℂ → ℂ} (ha : HolomorphicFamily F p 0)
    (hc : ∀ x r, 0 < r → AnalyticOnNhd ℂ (F x) (disc r) → EqOn (F x) 0 (disc r)) :
    ∀ᶠ y : P × ℂ in 𝓝 (p,0), F y.1 y.2 = 0 := by
  obtain ⟨U,hU,V,hV,h⟩ := mem_nhds_prod_iff.mp ha.2
  obtain ⟨r,hr,hV'⟩ := nhds_basis_closedBall.mem_iff.mp hV
  filter_upwards [prod_mem_nhds hU (closedBall_mem_nhds (0:ℂ) hr)] with ⟨x,z⟩ hmem
  have hx : x ∈ U := hmem.1
  have hz : z ∈ disc r := hmem.2
  have hd : AnalyticOnNhd ℂ (F x) (disc r) := fun w hw => h (show (x,w) ∈ U ×ˢ V from ⟨hx,hV' hw⟩)
  change F x z = 0
  exact hc x r hr hd hz

theorem center_family {F : P → Pair} (ha : HolomorphicFamily (fun x => I (F x)) p 0)
    (hc : ∀ x, Center (F x) (-1)) :
    ∀ᶠ y : P × ℂ in 𝓝 (p,0), I (F y.1) y.2 = 0 :=
  uniform_zero ha fun x _r hr hd => Cub.center_I (hc x) hr.le hd

def paramDivide (f : P × ℝ → ℂ → ℂ) (x : P × ℝ) (z : ℂ) :=
  divide (fun t => f (x.1,t) z) x.2

variable {f : P × ℝ → ℂ → ℂ} {s : ℝ} {z : ℂ}

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem paramDivide_eq (h : f (p,0) z = 0) :
    paramDivide f (p,s) z = paramDiff f (p,s) z := by
  simp only [paramDivide,paramDiff_value,h,sub_zero]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem paramDivide_spec (h : f (p,0) z = 0) (s : ℝ) :
    (s : ℂ)*paramDivide f (p,s) z = f (p,s) z := by
  rw [paramDivide_eq h,paramDiff_spec,h,sub_zero]

theorem holomorphic_paramDivide (h : HolomorphicFamily f (p,s) z)
    (h₀ : HolomorphicFamily f (p,0) z)
    (hv : ∀ᶠ y : P × ℂ in 𝓝 (p,z), f (y.1,0) y.2 = 0) :
    HolomorphicFamily (paramDivide f) (p,s) z := by
  apply (holomorphic_paramDiff h h₀).congr
  filter_upwards [(((continuous_fst.comp continuous_fst).prodMk continuous_snd).tendsto
    ((p,s),z)).eventually hv] with ⟨⟨x,u⟩,w⟩ hx
  exact (paramDivide_eq (s := u) hx).symm

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem paramDivide_zero (h : ∀ᶠ t in 𝓝 s, f (p,t) z = 0) : paramDivide f (p,s) z = 0 := by
  unfold paramDivide
  dsimp only [divide]
  split_ifs with hs
  · subst s
    rw [show deriv (fun t => f (p,t) z) 0 = deriv (fun _ => (0 : ℂ)) (0:ℝ) from
      Filter.EventuallyEq.deriv_eq h,deriv_const']
  · rw [h.self_of_nhds,zero_div]

omit [NormedSpace ℝ P] in
theorem family_radius {R : P × ℂ → Prop} (he : ∀ᶠ y in 𝓝 (p,0), R y) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ ball p r, ∀ z ∈ disc r, R (x,z) := by
  obtain ⟨r,hr,h⟩ := nhds_basis_closedBall.mem_iff.mp he
  refine ⟨r,hr,fun x hx z hz => h ?_⟩
  exact show dist (x,z) (p,(0:ℂ)) ≤ r from max_le (le_of_lt hx) hz

end
end SmalePugh.Proof
end

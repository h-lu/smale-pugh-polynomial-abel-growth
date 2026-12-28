module

public import SmalePugh.Proof.RescaledCorrection
import Mathlib.Tactic.Linarith

/-!
# Construction of actual references from bounded corrections
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Gaps
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Real Polynomial Kinetics Generic Scalar

variable {α : Type} {l : Filter α} {δ h τ : α → ℝ} {D : α → Drive} {c : ℝ}

theorem shot_convergence {x v : ℝ → ℝ} {R : α → ℝ} {d : Drive} (hc : c ∈ unitSeg)
    (hv : Drive.Varies l D d) (hδ : Tendsto δ l (𝓝[>] 0))
    (hh : Tendsto (fun i => h i/δ i) l (𝓝 0))
    (ht : Tendsto τ l (𝓝[>] 0)) (hr : Tendsto R l (𝓝 (x c)))
    (hx : Derives x v unitSeg) (he : Continuous v) (heq : ∀ t ∈ unitSeg,
      v t = d.A.eval t + d.B.eval t * √(d.F.eval t)) :
    TendstoUniformlyOn (fun i => (D i).Y (δ i) (h i) (τ i) c (R i)) x l unitSeg := by
  let X := fun i => (D i).Y (δ i) (h i) (τ i) c (R i)
  have hb := (hδ.eventually self_mem_nhdsWithin).and (ht.eventually self_mem_nhdsWithin)
  have hy := hb.mono fun i hi => (D i).based (h i) hi.1 hi.2 hc (R i)
  refine integrated hc hx (hy.mono fun i hi => hi.2)
    (hr.congr' (hy.mono fun i hi => hi.1.symm)) ?_
  intro t hm
  have h₁ := clipped_small (hδ.comp tendsto_fst) (hh.comp tendsto_fst)
    (fun z : α × ℝ => X z.1 z.2) Prod.snd (l := l ×ˢ 𝓝 t)
  have h₂ := floor_limit ((tendsto_nhdsWithin_iff.mp ht).1.comp tendsto_fst)
    ((hv.F t).add h₁)
  have hu := ((hv.A t).add ((hv.B t).mul h₂)).sub ((he.tendsto t).comp tendsto_snd)
  have hz (u : ℝ) : floorRoot 0 (u+0) = √u := by
    rw [floorRoot,add_zero,zero_pow (by decide : 2 ≠ 0)]
    rcases le_total 0 u with h|h
    · rw [max_eq_left h]
    rw [max_eq_right h,sqrt_zero,sqrt_eq_zero_of_nonpos h]
  rw [hz,heq _ hm] at hu
  simp only [sub_self] at hu
  exact hu

theorem Correction.cont {d : Drive} {h₀ τ₀ : ℝ} {y : ℝ → ℝ} (hy : Correction d h₀ τ₀ y) :
    ContinuousOn (d.U h₀ y) unitSeg :=
  d.F.continuous.continuousOn.add (continuousOn_const.mul (Derives.cont hy))

theorem Correction.reference {p : Pair} {σ h₀ τ₀ : ℝ} {d : Drive} {y : ℝ → ℝ}
    (hy : Correction d h₀ τ₀ y)
    (ha : ∀ t, -2*p.1.eval t = d.F.derivative.eval t + 2*h₀*d.A.eval t)
    (hb : ∀ t, -σ*p.2.eval t = h₀*d.B.eval t)
    (he : d.U h₀ y 0 = d.U h₀ y 1) (hu : ∀ t ∈ unitSeg, τ₀^2 ≤ d.U h₀ y t) :
    Reference p σ (d.U h₀ y) := by
  refine ⟨he,fun t ht => (sq_nonneg τ₀).trans (hu t ht),?_⟩
  unfold Follows
  rw [uIcc_of_le zero_le_one]
  refine ⟨rfl,hy.cont,fun t ht => ?_⟩
  convert (d.F.hasDerivAt t).hasDerivWithinAt.add ((hy t ht).const_mul (2*h₀)) using 1
  · rfl
  simp only [drift,Drive.rhs,ha]
  have he' := floor_eq (hu t ht)
  unfold Drive.U at *
  rw [he']
  linear_combination 2*√(d.F.eval t + 2*h₀*y t) * hb t

end
end SmalePugh.Proof.Gaps
end

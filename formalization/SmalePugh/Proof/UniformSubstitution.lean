module

public import SmalePugh.Proof.PolePassage
import Mathlib.Tactic.Linarith

/-!
# A uniform substitution lemma on the compact time interval
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Cub
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Polynomial

theorem uniform_substitution {P : Type} [TopologicalSpace P] {a : P}
    {p : ℕ → P} {g : ℝ → ℝ} {f : ℕ → ℝ → ℝ} (H : P → ℝ → ℝ → ℝ)
    (hp : Tendsto p atTop (𝓝 a)) (hg : Continuous g)
    (hf : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ t ∈ segment, |f i t-g t| < ε)
    (hc : ∀ t ∈ segment, ContinuousAt (fun x : P × ℝ × ℝ => H x.1 x.2.1 x.2.2) (a,t,g t)) :
    TendstoUniformlyOn (fun i t => H (p i) t (f i t)) (fun t => H a t (g t)) atTop segment := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hv : ∀ᶠ v : P × ℝ in 𝓝 (a,0), ∀ t ∈ segment,
      dist (H a t (g t)) (H v.1 t (g t+v.2)) < ε := by
    apply compact_uniform isCompact_uIcc
    intro t ht
    have h₁ : ContinuousAt (fun x : (P × ℝ) × ℝ => H a x.2 (g x.2)) ((a,0),t) :=
      (hc t ht).comp (x := ((a,(0:ℝ)),t)) (g := fun w : P × ℝ × ℝ => H w.1 w.2.1 w.2.2) (f := fun x : (P × ℝ) × ℝ => (a,x.2,g x.2)) (by fun_prop)
    have h₂ : ContinuousAt (fun x : (P × ℝ) × ℝ => H x.1.1 x.2 (g x.2+x.1.2)) ((a,0),t) := by
      have hh := hc t ht
      rw [← add_zero (g t)] at hh
      exact hh.comp (x := ((a,(0:ℝ)),t)) (g := fun w : P × ℝ × ℝ => H w.1 w.2.1 w.2.2) (f := fun x : (P × ℝ) × ℝ => (x.1.1,x.2,g x.2+x.1.2)) (by fun_prop)
    exact (h₁.dist h₂).eventually (gt_mem_nhds (by simpa using hε))
  obtain ⟨U,hU,V,hV,h⟩ := mem_nhds_prod_iff.mp hv
  obtain ⟨η,hη,hsub⟩ := Metric.mem_nhds_iff.mp hV
  filter_upwards [hp.eventually hU,hf η hη] with i hi hη' t ht
  have hw : f i t-g t ∈ V := hsub (by simpa [Metric.mem_ball,Real.dist_eq] using hη' t ht)
  simpa using h (show (p i,f i t-g t) ∈ U ×ˢ V from ⟨hi,hw⟩) t ht

def errorLaw (v : Col) (t y : ℝ) :=
  (v 0 + v 1*U.derivative.eval t + v 2*L.derivative.eval t)*y/(1+v 3*y)

theorem error_limit {p : ℕ → Col} {c : ℝ} {g : ℝ → ℝ} {f : ℕ → ℝ → ℝ}
    (hp : Tendsto p atTop (𝓝 ![0,0,c,0])) (hg : Continuous g)
    (hf : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ t ∈ segment, |f i t-g t| < ε)
    (hF : ∀ i, ContinuousOn (f i) segment)
    (hd : ∀ᶠ i in atTop, ∀ t ∈ segment, 1+p i 3 * f i t ≠ 0) :
    Tendsto (fun i => ∫ t in (-1:ℝ)..1, errorLaw (p i) t (f i t)) atTop (𝓝 (c*intL g)) := by
  have hs := uniform_substitution errorLaw hp hg hf (by
    intro t _
    unfold errorLaw
    apply ContinuousAt.div
    · fun_prop
    · fun_prop
    · simp)
  have hc : ∀ᶠ i in atTop, ContinuousOn (fun t => errorLaw (p i) t (f i t)) segment := by
    filter_upwards [hd] with i hi
    have := hF i
    unfold errorLaw
    apply ContinuousOn.div _ _ hi <;> fun_prop
  have he : (∫ t in (-1:ℝ)..1, errorLaw ![0,0,c,0] t (g t)) = c*intL g := by
    rw [intL,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    simp [errorLaw,mul_assoc]
  rw [← he]
  exact hs.tendsto_intervalIntegral_of_continuousOn hc

end
end SmalePugh.Proof.Cub
end

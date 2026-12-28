module

public import SmalePugh.Proof.WeightSphere
public import SmalePugh.Proof.CommonRadius
import Mathlib.Tactic.Linarith

/-!
# The adapted coordinates and three small ratios on an extreme sequence
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Weight
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Cub Inverse Polynomial
open scoped ContDiff


variable {u : ℕ → Chart} {x : Chart}

theorem adapt_cont {x : Chart} (hx : x 1 ≠ 0) : ContinuousAt adapt x := by
  rw [continuousAt_pi]
  intro i
  fin_cases i <;> simp [adapt,Chart.beta] <;> first | exact (continuous_apply _).continuousAt | fun_prop (disch := exact hx)

theorem adapt_extreme (hv : x.valid) (he : x.extreme)
    (ha : x 6 = 0) (hb : x 7 = 0) (hc : x 8 = 0) :
    x 1 ≠ 0 ∧ x 1*x 2 ≠ 0 ∧ ∃ σ ∈ signs, adapt x = extremePoint (x 1*x 2) σ := by
  obtain ⟨h₀,h₄,h₅,h,h₂⟩ := he
  have h₁ : x 1 ≠ 0 := by
    intro hn
    have ha' := hv.1; rw [h₀,hn] at ha'; norm_num at ha'
  have hx : (x 2)^2 = (7*x 3)^2 := by rw [h]; ring
  obtain ⟨σ,hσ,hs⟩ : ∃ σ ∈ signs, x 3 = σ*x 2/7 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx with h'|h'
    · exact ⟨1,Or.inl rfl,by linarith⟩
    exact ⟨-1,Or.inr rfl,by linarith⟩
  refine ⟨h₁,mul_ne_zero h₁ h₂.ne',σ,hσ,?_⟩
  simp [adapt,extremePoint,Chart.beta,h₀,h₄,h₅,ha,hb,hc,hs]
  ring

structure ExtremeSeq (a : ℕ → Adapt) (q σ : ℝ) : Prop where
  ne : q ≠ 0
  sign : σ ∈ signs
  limit : Tendsto a atTop (𝓝 (extremePoint q σ))
  gamma : ∀ᶠ n in atTop, a n 4 ≠ 0
  small : ∀ i : Fin 8, 5 ≤ i → Tendsto (fun n => a n i/a n 4) atTop (𝓝 0)

theorem extreme_seq (hu : ExtremalLimit u x) (hv : ∀ i, (u i).valid)
    (hd : ∀ i, 0 < (u i).delta) :
    (∀ᶠ i in atTop, (adapt (u i)).pair = (u i).data) ∧
    ∃ q σ, ExtremeSeq (adapt ∘ u) q σ := by
  obtain ⟨ht,hx,he,_,ha,hb,hc,hs,c,hn,hg⟩ := hu
  obtain ⟨h₁,hq,σ,hσ,hx'⟩ := adapt_extreme hx he ha hb hc
  have hu₁ := tendsto_pi_nhds.mp ht 1
  have hn₁ := hu₁.eventually (eventually_ne_nhds h₁)
  refine ⟨hn₁.mono fun i hi => adapt_eq (u i) (hv i) hi,x 1*x 2,σ,hq,hσ,?_,?_,?_⟩
  · rw [← hx']
    exact (adapt_cont h₁).tendsto.comp ht
  · filter_upwards [hn₁,hg.eventually (eventually_ne_nhds hn)] with i hi hi'
    exact div_ne_zero (neg_ne_zero.mpr (fun he => hi' (by simp [he]))) hi
  have ht₄ : Tendsto (fun n => adapt (u n) 4/(u n).delta) atTop (𝓝 (-c/x 1)) := by
    apply (hg.neg.div hu₁ h₁).congr'
    filter_upwards with n
    simp [adapt,neg_div,div_right_comm]
  have hu' : Tendsto (fun n => adapt (u n) 5/(u n).delta) atTop (𝓝 0) := by
    have hd' := (hs 6 (by simp)).neg.div hu₁ h₁
    rw [neg_zero,zero_div] at hd'
    apply hd'.congr'
    filter_upwards with n
    simp [adapt,neg_div,div_right_comm]
  intro i hi
  have hm : Tendsto (fun n => adapt (u n) i/(u n).delta) atTop (𝓝 0) := by
    have : i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases this with rfl|rfl|rfl
    · exact hu'
    · exact hs 7 (by simp)
    exact hs 8 (by simp)
  have ha' := hm.div ht₄ (div_ne_zero (neg_ne_zero.mpr hn) h₁)
  rw [zero_div] at ha'
  apply ha'.congr'
  filter_upwards with n
  exact div_div_div_cancel_right₀ (hd n).ne' _ _

end
end SmalePugh.Proof.Weight
end

module

public import SmalePugh.Proof.RealMass
import Mathlib.Tactic.Linarith

/-!
# Comparing analytic orders along a common punctured approach
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section


variable {K L : Type} [RCLike K] [RCLike L] {f : K → K} {g : L → L}
  {x : K} {y : L} {ι : Type} {l : Filter ι} [l.NeBot] {u : ι → K} {v : ι → L}

theorem order_compare (hf : AnalyticAt K f x) (hg : AnalyticAt L g y)
    (hu : Tendsto u l (𝓝 x)) (hv : Tendsto v l (𝓝 y))
    (hn : ∀ᶠ i in l, u i ≠ x)
    (he : ∀ᶠ i in l, ‖u i - x‖ = ‖v i - y‖ ∧ ‖f (u i)‖ = ‖g (v i)‖) :
    analyticOrderAt f x ≤ analyticOrderAt g y := by
  by_contra! h
  obtain ⟨n, hn'⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_lt h)
  rw [← hn'] at h
  have h' : ((n+1 : ℕ) : ℕ∞) ≤ analyticOrderAt f x := by
    obtain htop | ⟨m,hm⟩ := eq_or_ne (analyticOrderAt f x) ⊤ |>.imp_right ENat.ne_top_iff_exists.mp
    · rw [htop]; exact le_top
    rw [← hm] at h ⊢
    exact_mod_cast Nat.succ_le_of_lt (show n < m by exact_mod_cast h)
  obtain ⟨a,ha,hea⟩ := (natCast_le_analyticOrderAt hf).mp h'
  obtain ⟨b,hb,hb',heb⟩ := hg.analyticOrderAt_eq_natCast.mp hn'.symm
  have eq : (fun i => ‖b (v i)‖) =ᶠ[l] fun i => ‖u i - x‖ * ‖a (u i)‖ := by
    filter_upwards [hn,he,hu.eventually hea,hv.eventually heb] with i hi hi' h₁ h₂
    have h₃ := hi'.2
    rw [h₁,h₂,norm_smul,norm_smul,norm_pow,norm_pow,← hi'.1,pow_succ,mul_assoc] at h₃
    exact mul_left_cancel₀ (pow_ne_zero n (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hi))) h₃.symm
  have h₀ := tendsto_nhds_unique (hb.continuousAt.tendsto.comp hv).norm
    ((((hu.sub_const x).norm).mul (ha.continuousAt.tendsto.comp hu).norm).congr' eq.symm)
  exact hb' (norm_eq_zero.mp (by simpa using h₀))

theorem order_isometry {j : K → L} (hj : Isometry j)
    (hf : AnalyticAt K f x) (hg : AnalyticAt L g (j x))
    (he : ∀ᶠ t in 𝓝 x, ‖f t‖ = ‖g (j t)‖) :
    analyticOrderAt g (j x) = analyticOrderAt f x := by
  have h₁ : Tendsto id (𝓝[≠] x) (𝓝 x) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h₂ := (hj.continuous.tendsto x).comp h₁
  have h₃ : ∀ᶠ t in 𝓝[≠] x, t ≠ x := self_mem_nhdsWithin
  have h₄ (t : K) : ‖j t - j x‖ = ‖t - x‖ := by
    rw [← dist_eq_norm,← dist_eq_norm,hj.dist_eq]
  exact le_antisymm
    (order_compare hg hf h₂ h₁ (h₃.mono fun _ h => hj.injective.ne h)
      ((he.filter_mono nhdsWithin_le_nhds).mono fun t ht => ⟨h₄ t,ht.symm⟩))
    (order_compare hf hg h₁ h₂ h₃
      ((he.filter_mono nhdsWithin_le_nhds).mono fun t ht => ⟨(h₄ t).symm,ht⟩))

end
end SmalePugh.Proof
end

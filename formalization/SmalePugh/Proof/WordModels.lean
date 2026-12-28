module

public import SmalePugh.Proof.WordEcho
import Mathlib.Tactic.Linarith

/-!
# Relating local coefficients to physical words at positive parameters
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Fusion
open SmalePugh.Support.Growth
@[expose] public section


abbrev Family := ℝ → Word
abbrev Evaluation := ℝ → ℝ → ℝ

def Models (z : ℝ) (U : Evaluation) (A : GermFn) : Prop :=
  Motion z A ∧ ∀ᶠ w in 𝓝 ((0,z) : ℝ × ℝ), 0 < w.1 → A w = U w.1 w.2

variable {z : ℝ} {p : ℕ} {A B : GermFn} {U V : Evaluation} {f : ℝ → ℝ}

theorem leading_iff : Leading U V p f ↔ ∀ z : ℝ, 0 < z →
    ∃ A B, Models z U A ∧ Models z V B ∧ Head z p f (A-B) := by
  constructor
  · intro h z hz
    obtain ⟨A,B,E,a,b,e,he⟩ := h z hz
    have ht := ((continuous_const.prodMk continuous_id).tendsto z).eventually he
    obtain ⟨t,htp,s,hts⟩ := mem_nhds_prod_iff.mp he
    have hf₀ : AnalyticAt ℝ f z := by
      obtain ⟨u,hu,hu'⟩ := Eventually.exists (show ∀ᶠ u : ℝ in 𝓝[>] 0,
        u ∈ t ∧ 0 < u ∧ AnalyticAt ℝ A (u,z) ∧ AnalyticAt ℝ B (u,z) ∧ AnalyticAt ℝ E (u,z) from by
          have hg : Tendsto (fun u : ℝ => (u,z)) (𝓝[>] 0) (𝓝 (0,z)) :=
            (continuous_id.prodMk continuous_const).continuousWithinAt
          exact Eventually.and (mem_nhdsWithin_of_mem_nhds htp : ∀ᶠ u in 𝓝[>] (0:ℝ), u ∈ t)
            (Eventually.and self_mem_nhdsWithin (hg.eventually (a.eventually_analyticAt.and
              (b.eventually_analyticAt.and e.eventually_analyticAt)))))
      obtain ⟨hu₀,ha,hb,hE⟩ := hu'
      apply (((ha.curry_right.sub hb.curry_right).div analyticAt_const
        (pow_ne_zero p hu₀.ne')).sub (analyticAt_const.mul hE.curry_right)).congr
      filter_upwards [hts.1] with x hx
      have eqn : A (u,x) - B (u,x) = u^p*(f x+u*E (u,x)) := (hts.2 ⟨hu,hx⟩).2.2.2
      change (A (u,x)-B (u,x))/u^p - u*E (u,x) = f x
      rw [eqn,mul_div_cancel_left₀ _ (pow_ne_zero _ hu₀.ne'),add_sub_cancel_right]
    have hf : AnalyticAt ℝ (fun w : ℝ × ℝ => f w.2) (0,z) := hf₀.comp analyticAt_snd
    refine ⟨A,B,⟨⟨a,ht.mono fun _ hw => hw.1⟩,he.mono fun _ hw hv => (hw.2.2.1 hv).1⟩,
      ⟨⟨b,ht.mono fun _ hw => hw.2.1⟩,he.mono fun _ hw hv => (hw.2.2.1 hv).2⟩,
      fun w => f w.2 + w.1 * E w,hf.add (analyticAt_fst.mul e),?_,he.mono fun _ hw => hw.2.2.2⟩
    exact Eventually.of_forall fun x => by simp [atZero]
  · intro h z hz
    obtain ⟨A,B,a,b,H,hH,hf,he⟩ := h z hz
    obtain ⟨E,e,hd⟩ := factor hH
    refine ⟨A,B,E,a.1.1,b.1.1,e,?_⟩
    have ht := continuous_snd.tendsto ((0,z) : ℝ × ℝ)
    filter_upwards [a.2,b.2,he,ht.eventually a.1.2,ht.eventually b.1.2,ht.eventually hf]
      with w ha hb hw h₁ h₂ h₃
    refine ⟨h₁,h₂,fun hu => ⟨ha hu,hb hu⟩,?_⟩
    rw [← Pi.sub_apply,hw,hd,h₃]

def program (first : Bool) (a : Family) : Evaluation := fun u => run first (a u)

def cat (a b : Family) : Family := fun u => a u ++ b u

variable {first : Bool} {a b : Family}

theorem run_append (first : Bool) (a b : Word) (z : ℝ) :
    run first (a ++ b) z = run first b (run first a z) := List.foldl_append

theorem models_cat (h : Models z (program first a) A) (k : Models z (program first b) B) :
    Models z (program first (cat a b)) (act A B) := by
  refine ⟨h.1.act k.1,?_⟩
  filter_upwards [h.2,h.1.shift.eventually k.2] with w hw kw
  intro hu
  rw [act,kw hu,hw hu]
  exact (run_append first (a w.1) (b w.1) w.2).symm

end
end SmalePugh.Proof.Fusion
end

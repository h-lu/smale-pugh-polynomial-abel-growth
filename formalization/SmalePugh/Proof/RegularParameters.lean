module

public import SmalePugh.Proof.CriticalValues
import Mathlib.Tactic.Linarith

/-!
# A single perturbation parameter making all transverse Abel returns hyperbolic
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Generic
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open MeasureTheory Polynomial

theorem critical_countable (F : ℝ × ℝ → ℝ) :
    {s | ∃ x, Singular F (x,s)}.Countable := by
  let S := {p | Singular F p}
  obtain ⟨D,hD,hd⟩ := TopologicalSpace.exists_countable_dense S
  apply (hD.image (fun p : S => p.val.2)).mono
  rintro s ⟨x,hx⟩
  let p : S := ⟨(x,s),hx⟩
  have he : ∀ᶠ u : S in 𝓝 p, u.val.2 = s :=
    ((continuous_subtype_val.tendsto p).eventually (critical_local hx)).mono
      fun u hu => hu u.property
  obtain ⟨y,hy,h⟩ := hd.inter_nhds_nonempty he
  exact ⟨y,hy,h⟩

theorem regular_parameters (F : ℝ × ℝ → ℝ) :
    ∃ᶠ s : ℝ in 𝓝[>] 0, ∀ x : ℝ, ¬ Singular F (x,s) := by
  intro h
  have he : {s | ∃ x, Singular F (x,s)} ∈ 𝓝[>] 0 := by
    filter_upwards [h] with s hs
    exact not_forall_not.mp hs
  obtain ⟨b,hb,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  exact (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr hb)).ne'
    (measure_mono_null hs ((critical_countable F).measure_zero volume))

def Family (p : ℝ → Pair) : Prop :=
  ∀ a b s : ℝ, AnalyticAt ℝ (fun u => Arc.coeff (K := ℝ) a b (p u).1) s ∧
    AnalyticAt ℝ (fun u => Arc.coeff (K := ℝ) a b (p u).2) s

def EndMap (p : ℝ → Pair) (w : ℝ × ℝ) := ret (p w.2) 0 w.1 - w.1

variable {p : ℝ → Pair} {x s : ℝ}

theorem Family.analytic (h : Family p) (hx : x ∈ domain (p s) 0) :
    AnalyticAt ℝ (EndMap p) (x,s) := by
  obtain ⟨ha,hb⟩ := h 0 1 s
  have h₁ : AnalyticAt ℝ (fun w : ℝ × ℝ => Arc.coeff (K := ℝ) 0 1 (p w.2).1) (x,s) :=
    ha.comp (x := (x,s)) analyticAt_snd
  have h₂ : AnalyticAt ℝ (fun w : ℝ × ℝ => Arc.coeff (K := ℝ) 0 1 (p w.2).2) (x,s) :=
    hb.comp (x := (x,s)) analyticAt_snd
  obtain ⟨u,hu,_,he⟩ := Arc.analytic_ivp h₁ h₂ analyticAt_fst (Arc.ivp_of_solves (path_solves hx))
  have hf := ((ContinuousMap.evalCLM ℝ (M := ℝ) (Arc.final 0 1)).analyticAt _).comp hu
  exact (hf.congr (he.mono fun w hw => hw.ret_eq)).sub analyticAt_fst

def RegularAt (p : ℝ → Pair) (s : ℝ) : Prop :=
  ∀ x ∈ closed (p s) 0, deriv (fun u => ret (p u) 0 x) s ≠ 0 → Hyperbolic (p s) 0 x

theorem Family.regular (h : Family p) : ∃ᶠ s : ℝ in 𝓝[>] 0, RegularAt p s := by
  apply (regular_parameters (EndMap p)).mono
  intro s hs x hx hd
  have ha := h.analytic hx.1
  have ht := (analytic_ret hx.1).differentiableAt.hasDerivAt
  refine ⟨hx,_,fun he => hs x ⟨ha,sub_eq_zero.mpr hx.2,?_,?_⟩,ht⟩
  · change deriv (fun u => ret (p u) 0 x - x) s ≠ 0
    rwa [deriv_sub_const]
  · exact ((ht.sub (hasDerivAt_id' x)).deriv.trans (sub_eq_zero.mpr he))

end
end SmalePugh.Proof.Generic
end

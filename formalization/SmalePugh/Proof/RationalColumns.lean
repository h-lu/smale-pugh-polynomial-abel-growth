module

public import SmalePugh.Proof.RealCopy
public import SmalePugh.Proof.RationalTime
import Mathlib.Tactic.Linarith

/-!
# Density of actual rational cubics, optionally preserving the zero mean
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Weight
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Cub Inverse Polynomial
open scoped ContDiff


def RatCol (v : Col) : Prop := v 3 ≠ 0 ∧ ∀ i, ∃ q : ℚ, v i = q

theorem rational_columns (x : Col) {U : Set Col} (hu : U ∈ 𝓝 x) :
    ∃ y ∈ U, RatCol y := by
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp hu
  have hs (i : Fin 4) : ∃ r : ℚ, (r:ℝ) ≠ 0 ∧ |(r:ℝ)-x i| < ε := by
    rcases lt_or_ge (x i) 0 with h|h
    · obtain ⟨r,hr,hr'⟩ := exists_rat_btwn (sub_lt_self (x i) hε)
      exact ⟨r,(hr'.trans h).ne,abs_lt.mpr ⟨by linarith,by linarith⟩⟩
    obtain ⟨r,hr,hr'⟩ := exists_rat_btwn (lt_add_of_pos_right (x i) hε)
    exact ⟨r,(h.trans_lt hr).ne',abs_lt.mpr ⟨by linarith,by linarith⟩⟩
  choose r hn hr using hs
  refine ⟨fun i => (r i:ℝ),hb ?_,hn 3,fun i => ⟨r i,rfl⟩⟩
  rw [Metric.mem_ball,dist_eq_norm,pi_norm_lt_iff hε]
  exact hr

theorem rational_pair {v : Cubics} (h₁ : RatCol v.1) (h₂ : RatCol v.2) :
    RationalCubics (pair v) := by
  have hc := vec_pair v
  have ha (i : Fin 4) : (pair v).1.coeff i.val = v.1 i :=
    congrFun (congrArg Prod.fst hc) i
  have hb (i : Fin 4) : (pair v).2.coeff i.val = v.2 i :=
    congrFun (congrArg Prod.snd hc) i
  obtain ⟨d₁,d₂⟩ := degree_pair v
  refine ⟨natDegree_eq_of_le_of_coeff_ne_zero d₁ ((ha 3) ▸ h₁.1),
    natDegree_eq_of_le_of_coeff_ne_zero d₂ ((hb 3) ▸ h₂.1),fun n => ?_⟩
  by_cases hn : n < 4
  · let i : Fin 4 := ⟨n,hn⟩
    rw [show n = i.val from rfl,ha,hb]
    exact ⟨h₁.2 i,h₂.2 i⟩
  have hn' : 3 < n := by omega
  rw [coeff_eq_zero_of_natDegree_lt (d₁.trans_lt hn'),
    coeff_eq_zero_of_natDegree_lt (d₂.trans_lt hn')]
  exact ⟨⟨0,by simp⟩,⟨0,by simp⟩⟩

def clearMean (v : Col) : Col := ![-v 2/3,v 1,v 2,v 3]

theorem clear_continuous : Continuous clearMean := by
  apply continuous_pi
  intro i; fin_cases i <;> simp [clearMean] <;> fun_prop

theorem clear_rat {v : Col} (h : RatCol v) : RatCol (clearMean v) := by
  obtain ⟨q,hq⟩ := h.2 2
  refine ⟨h.1,fun i => ?_⟩
  fin_cases i
  · exact ⟨-q/3,by simp [clearMean,hq]⟩
  exacts [h.2 1,h.2 2,h.2 3]

theorem approx_col (b : Prop) (x : Col) (hx : b → average x = 0)
    {U : Set Col} (hu : U ∈ 𝓝 x) : ∃ y ∈ U, RatCol y ∧ (b → average y = 0) := by
  by_cases h : b
  · have he : clearMean x = x := by
      have hv := hx h
      unfold average at hv
      funext i; fin_cases i <;> simp [clearMean]; linarith
    have ht := clear_continuous.tendsto x
    rw [he] at ht
    obtain ⟨v,hv,hr⟩ := rational_columns x (ht hu)
    exact ⟨clearMean v,hv,clear_rat hr,fun _ => by simp [average,clearMean,neg_div]⟩
  obtain ⟨v,hv,hr⟩ := rational_columns x hu
  exact ⟨v,hv,hr,fun hb => False.elim (h hb)⟩

theorem approx_adapt {x : Adapt} (hx : x 0 ≠ 0) {P : Adapt → Prop}
    (h : ∀ᶠ y in 𝓝 x, P y) (b : Prop) (hb : b → x 7 = 0) :
    ∃ a, P a ∧ RationalCubics a.pair ∧ (b → a 7 = 0) := by
  have he : first (acols x).1 ≠ 0 := by simpa [acols] using hx
  have hc : Continuous (fun v : Cubics => first v.1) := by unfold first; fun_prop
  have ht := (adapted_analytic he).continuousAt.tendsto
  rw [adapted_acols _ hx] at ht
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp
    ((ht.eventually h).and (hc.continuousAt.eventually_ne he))
  have h₇ : average (acols x).2 = x 7 := congrFun (adapted_acols _ hx) 7
  obtain ⟨u,hu,hu'⟩ := rational_columns _ hU
  obtain ⟨v,hv,hv',hv''⟩ := approx_col b _ (fun h => h₇.trans (hb h)) hV
  obtain ⟨hP,hne⟩ := hUV (show (u,v) ∈ U ×ˢ V from ⟨hu,hv⟩)
  exact ⟨adapted (u,v),hP,by rw [adapt_data,acols_adapted _ hne]; exact rational_pair hu' hv',hv''⟩

end
end SmalePugh.Proof.Weight
end

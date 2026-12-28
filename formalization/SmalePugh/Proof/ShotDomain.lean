module

public import SmalePugh.Proof.ReferenceTest
public import SmalePugh.Proof.Isolation
import Mathlib.Tactic.Linarith

/-!
# Existence, order and continuity of Abel shots on oriented segments
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Generic
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Arc

def shotDomain (p : Pair) (a b : ℝ) : Set ℝ :=
  {x | ∃ U, IVP (coeff a b p.1) (coeff a b p.2) x U}

open Classical in
def shot (p : Pair) (a b x : ℝ) : Arc a b ℝ :=
  if h : x ∈ shotDomain p a b then h.choose else 0

def endpoint (p : Pair) (a b x : ℝ) := shot p a b x (final a b)

variable {p : Pair} {a b s x y : ℝ} {u : ℝ → ℝ}

theorem shot_ivp (h : x ∈ shotDomain p a b) :
    IVP (coeff a b p.1) (coeff a b p.2) x (shot p a b x) := by
  rw [shot,dite_eq_left h]
  exact h.choose_spec

theorem shot_solves (h : x ∈ shotDomain p a b) :
    Solves p a b x (out (shot p a b x)) :=
  (ivp_iff_solves _).mp (shot_ivp h)

theorem shot_of_solves (h : Solves p a b x u) :
    x ∈ shotDomain p a b ∧ EqOn (out (shot p a b x)) u (uIcc a b) ∧ endpoint p a b x = u b := by
  have hx : x ∈ shotDomain p a b := ⟨_,ivp_of_solves h⟩
  have he := (shot_ivp hx).unique (ivp_of_solves h)
  exact ⟨hx,fun t ht => by rw [he,out_mem _ ht]; rfl,by rw [endpoint,he]; rfl⟩

theorem shot_strict (hx : x ∈ shotDomain p a b) (hy : y ∈ shotDomain p a b)
    (h : x < y) (t : uIcc a b) : shot p a b x t < shot p a b y t := by
  rw [← sub_pos,(shot_ivp hy).diff (shot_ivp hx),← Real.exp_eq_exp_ℝ]
  exact mul_pos (sub_pos.mpr h) (Real.exp_pos _)

theorem shot_mono (hx : x ∈ shotDomain p a b) (hy : y ∈ shotDomain p a b)
    (h : x ≤ y) (t : uIcc a b) : shot p a b x t ≤ shot p a b y t :=
  h.eq_or_lt.elim (fun he => by rw [he]) fun hl => (shot_strict hx hy hl t).le

theorem end_strict : StrictMonoOn (endpoint p a b) (shotDomain p a b) :=
  fun _ hx _ hy h => shot_strict hx hy h (final a b)

theorem shot_chart {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {q : E → Pair} {r : E → ℝ} {z : E}
    (ha : AnalyticAt ℝ (fun v => coeff (K := ℝ) a b (q v).1) z)
    (hb : AnalyticAt ℝ (fun v => coeff (K := ℝ) a b (q v).2) z)
    (hr : AnalyticAt ℝ r z) (hx : r z ∈ shotDomain (q z) a b) :
    AnalyticAt ℝ (fun v => shot (q v) a b (r v)) z ∧
      ∀ᶠ v in 𝓝 z, r v ∈ shotDomain (q v) a b := by
  obtain ⟨w,hw,_,he⟩ := analytic_ivp ha hb hr (shot_ivp hx)
  have hd : ∀ᶠ v in 𝓝 z, r v ∈ shotDomain (q v) a b := he.mono fun v hv => ⟨w v,hv⟩
  exact ⟨hw.congr ((hd.and he).mono fun _ h => h.2.unique (shot_ivp h.1)),hd⟩

theorem shot_fixed (hx : x ∈ shotDomain p a b) :
    AnalyticAt ℝ (shot p a b) x ∧ ∀ᶠ z in 𝓝 x, z ∈ shotDomain p a b :=
  shot_chart (q := fun _ => p) analyticAt_const analyticAt_const analyticAt_id hx

theorem Family.shot_near {q : ℝ → Pair} (h : Family q) (hx : x ∈ shotDomain (q s) a b) :
    AnalyticAt ℝ (fun v => shot (q v) a b x) s ∧ ∀ᶠ z in 𝓝 s, x ∈ shotDomain (q z) a b :=
  shot_chart (q := q) (h a b s).1 (h a b s).2 (analyticAt_const (v := x)) hx

theorem shot_open (p : Pair) (a b : ℝ) : IsOpen (shotDomain p a b) :=
  isOpen_iff_mem_nhds.mpr fun _ h => (shot_fixed h).2

theorem end_cont (hx : x ∈ shotDomain p a b) : ContinuousAt (endpoint p a b) x :=
  (ContinuousMap.evalCLM ℝ (M := ℝ) (final a b)).continuous.continuousAt.comp
    (shot_fixed hx).1.continuousAt

theorem end_near {q : ℝ → Pair} (h : Family q) (hx : x ∈ shotDomain (q s) a b) :
    ContinuousAt (fun v => endpoint (q v) a b x) s :=
  (ContinuousMap.evalCLM ℝ (M := ℝ) (final a b)).continuous.continuousAt.comp
    (h.shot_near hx).1.continuousAt

theorem shot_connected (p : Pair) (a b : ℝ) : OrdConnected (shotDomain p a b) := by
  apply ordConnected_iff.mpr
  intro r hr s hs hrs
  let M := max ‖shot p a b r‖ ‖shot p a b s‖
  let V := bounded (K := ℝ) (coeff a b p.1) (coeff a b p.2) M
  have hV : IsClosed V := closed_bounded _ _ _
  have hD : V ⊆ shotDomain p a b := fun _ ⟨_,h,_⟩ => ⟨_,h⟩
  have hb : Icc r s ∩ shotDomain p a b ⊆ V := by
    rintro u ⟨⟨hru,hus⟩,hu⟩
    refine ⟨_,shot_ivp hu,(ContinuousMap.norm_le _ ((norm_nonneg _).trans
      (le_max_left _ _))).mpr fun t => ?_⟩
    have h1 : ‖shot p a b r t‖ ≤ M :=
      ((shot p a b r).norm_coe_le_norm t).trans (le_max_left _ _)
    have h2 : ‖shot p a b s t‖ ≤ M :=
      ((shot p a b s).norm_coe_le_norm t).trans (le_max_right _ _)
    rw [Real.norm_eq_abs,abs_le] at h1 h2 ⊢
    exact ⟨h1.1.trans (shot_mono hr hu hru t),(shot_mono hu hs hus t).trans h2.2⟩
  have hsub : Icc r s ⊆ shotDomain p a b ∪ Vᶜ := by
    intro u _
    exact (em (u ∈ V)).elim (fun h => Or.inl (hD h)) Or.inr
  by_contra hn
  obtain ⟨u,hu,hn⟩ := not_subset.mp hn
  obtain ⟨w,hw,hw₁,hw₂⟩ := isPreconnected_Icc (shotDomain p a b) Vᶜ (shot_open _ _ _)
    hV.isOpen_compl hsub ⟨r,left_mem_Icc.mpr hrs,hr⟩ ⟨u,hu,mt (@hD u) hn⟩
  exact hw₂ (hb ⟨hw,hw₁⟩)

theorem domain_iff : x ∈ shotDomain p 0 1 ↔ x ∈ domain p 0 :=
  ⟨fun h => ⟨_,shot_solves h⟩,fun h => (shot_of_solves (path_solves h)).1⟩

theorem Family.full_near {q : ℝ → Pair} (h : Family q) (hx : x ∈ domain (q s) 0) :
    ∀ᶠ v : ℝ × ℝ in 𝓝 (s,x), v.2 ∈ domain (q v.1) 0 := by
  obtain ⟨ha,hb⟩ := h 0 1 s
  have h₁ : AnalyticAt ℝ (fun v : ℝ × ℝ => coeff (K := ℝ) 0 1 (q v.1).1) (s,x) :=
    ha.comp (x := (s,x)) analyticAt_fst
  have h₂ : AnalyticAt ℝ (fun v : ℝ × ℝ => coeff (K := ℝ) 0 1 (q v.1).2) (s,x) :=
    hb.comp (x := (s,x)) analyticAt_fst
  have he := (shot_chart (q := fun v : ℝ × ℝ => q v.1) (r := Prod.snd)
    (a := 0) (b := 1) h₁ h₂ analyticAt_snd (domain_iff.mpr hx)).2
  exact he.mono fun v hv => domain_iff.mp hv


end
end SmalePugh.Proof.Generic
end

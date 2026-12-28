module

public import SmalePugh.Proof.Prescriptions
public import SmalePugh.Proof.StateCounts
import Mathlib.Tactic.Linarith

/-!
# Normalization preserves both strict amplitude margins
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Generic
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Polynomial

variable {p : Pair} {d : ℕ} {s σ r R r₀ R₀ : ℝ}

theorem scale_limit {ι : Type} {l : Filter ι} {q : ι → Pair}
    (hp : DegreeLE p d) (hd : ∀ᶠ i in l, DegreeLE (q i) d)
    (ha : ∀ j, Tendsto (fun i => (q i).1.coeff j) l (𝓝 (p.1.coeff j)))
    (hb : ∀ j, Tendsto (fun i => (q i).2.coeff j) l (𝓝 (p.2.coeff j))) :
    Tendsto (fun i => scale (q i)) l (𝓝 (scale p)) := by
  let f : Pair → Coeff d := fun v =>
    (fun j => v.1.coeff j,fun j => v.2.coeff j)
  have hf : Tendsto (fun i => f (q i)) l (𝓝 (f p)) :=
    (tendsto_pi_nhds.mpr fun j : Fin (d+1) => ha j).prodMk_nhds (tendsto_pi_nhds.mpr fun j : Fin (d+1) => hb j)
  have he (v : Pair) (hv : DegreeLE v d) : dataPair (f v) = v :=
    Prod.ext (recover_poly hv.1) (recover_poly hv.2)
  have ht := ((continuous_scale d).tendsto (f p)).comp hf
  rw [he _ hp] at ht
  exact ht.congr' (hd.mono fun i hi => congrArg scale (he _ hi))

theorem free_degree (hp : DegreeLE p d) (s : ℝ) : DegreeLE (free p s) d :=
  ⟨hp.1,(line_degree p.2 1 s).trans (max_le hp.2 (by simp))⟩

theorem free_scale (hp : DegreeLE p d) :
    Tendsto (fun s => scale (free p s)) (𝓝 0) (𝓝 (scale p)) := by
  apply scale_limit hp (Eventually.of_forall (free_degree hp)) (fun _ => tendsto_const_nhds)
  intro j
  simp only [free,line,coeff_add,coeff_C_mul]
  simpa using (tendsto_const_nhds (x := p.2.coeff j)).add
    ((tendsto_id : Tendsto (fun s : ℝ => s) (𝓝 0) (𝓝 0)).mul_const ((1:Polynomial ℝ).coeff j))

theorem count_map {U V : Set ℝ} (hs : 0 < s) (h : ∀ x ∈ U, s*x ∈ V) :
    U.encard ≤ V.encard := by
  have hi : Function.Injective (fun x => s*x) := fun _ _ he => mul_left_cancel₀ hs.ne' he
  rw [← hi.encard_image U]
  exact encard_mono (image_subset_iff.mpr h)

theorem push_branch (hs : 0 < s) {x : ℝ} (h : x ∈ branch p σ) :
    s*x ∈ branch (rescale s p) σ :=
  ⟨by rw [mul_left_comm]; exact mul_pos hs h.1,(scale_hyperbolic hs.ne').mpr h.2⟩

theorem push_small (hs : 0 < s) (hr : s*r₀ < r) :
    (small p σ r₀).encard ≤ (small (rescale s p) σ r).encard := by
  apply count_map hs
  intro x hx
  refine ⟨push_branch hs hx.1,fun t ht => ?_⟩
  have he : s*path p 0 x t = path (rescale s p) 0 (s*x) t :=
    eq_path (solves_rescale hs.ne' (path_solves hx.1.2.1.1)) (Icc_subset_uIcc ht)
  rw [← he,abs_mul,abs_of_pos hs]
  exact ⟨mul_pos hs (hx.2 t ht).1,(mul_lt_mul_of_pos_left (hx.2 t ht).2 hs).trans hr⟩

theorem push_large (hs : 0 < s) (hR : R < s*R₀) :
    (large p σ R₀).encard ≤ (large (rescale s p) σ R).encard := by
  apply count_map hs
  intro x hx
  refine ⟨push_branch hs hx.1,?_⟩
  rw [abs_mul,abs_of_pos hs]
  exact hR.trans (mul_lt_mul_of_pos_left hx.2 hs)

theorem normalize_brackets {m n : ℕ} (hd : DegreeLE p d)
    (hs : 0 < scale p) (hr : scale p*r₀ < r) (hR : R < scale p*R₀)
    (hR₀ : 0 < R₀) (h : ∀ σ ∈ signs, Pattern p (inner σ r₀) m ∧ Pattern p (outer σ R₀) n) :
    ∃ q : Pair, DegreeLE q d ∧ Normalized q ∧ ∀ σ ∈ signs,
      (m:ℕ∞) ≤ (small q σ r).encard ∧ (n:ℕ∞) ≤ (large q σ R).encard := by
  have he : ∀ᶠ t in 𝓝 (0:ℝ), ∀ σ ∈ signs,
      Pattern (free p t) (inner σ r₀) m ∧ Pattern (free p t) (outer σ R₀) n := by
    apply (show signs.Finite by simp [signs]).eventually_all.mpr
    intro σ hσ
    have hu := h σ hσ
    rw [← free_zero p] at hu
    exact (hu.1.near (free_family p)).and (hu.2.near (free_family p))
  have ht := free_scale hd
  obtain ⟨t,hg,hp,hq,hl,hu⟩ := ((free_family p).regular.and_eventually
    ((he.and ((ht.eventually (lt_mem_nhds hs)).and
      (((ht.mul_const r₀).eventually (gt_mem_nhds hr)).and
        ((ht.mul_const R₀).eventually (lt_mem_nhds hR))))).filter_mono nhdsWithin_le_nhds)).exists
  have hq' : 0 < scale (free p t) := hq
  refine ⟨rescale (scale (free p t)) (free p t),(degree_rescale hq'.ne' _ _).mpr (free_degree hd t),
    by rw [Normalized,scale_rescale,abs_of_pos hq',div_self hq'.ne'],?_⟩
  intro σ hσ
  constructor
  · apply le_trans _ (push_small hq' hl)
    rw [← hits_inner]
    exact (hp σ hσ).1.count fun x hx hc =>
      free_hyperbolic hg hc (right_ne_zero_of_mul (show 0 < σ*x from hx).ne')
  · apply le_trans _ (push_large hq' hu)
    rw [← hits_large hσ hR₀.le]
    exact (hp σ hσ).2.count fun x hx hc =>
      free_hyperbolic hg hc (right_ne_zero_of_mul (hR₀.trans (show R₀ < σ*x from hx)).ne')


end
end SmalePugh.Proof.Generic
end

module

public import SmalePugh.Proof.ExtremeQuartic
import Mathlib.Tactic.Linarith

/-!
# Whole-domain exclusion of additional real returns away from zero
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Cub
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Polynomial

theorem extreme_subseq {u : ℕ → Chart} {x : Chart} (he : ExtremalLimit u x)
    {l : ℕ → ℕ} (hl : StrictMono l) : ExtremalLimit (u ∘ l) x := by
  obtain ⟨ht,hx,hE,hN,hα,ha,hb,hv,c,hc,hβ⟩ := he
  exact ⟨ht.comp hl.tendsto_atTop,hx,hE,hN,hα,ha,hb,fun i hi =>
    (hv i hi).comp hl.tendsto_atTop,c,hc,hβ.comp hl.tendsto_atTop⟩

theorem extreme_convergence {u : ℕ → Chart} {x : Chart} (he : ExtremalLimit u x) :
    Tendsto (fun n => vec (u n).data) atTop (𝓝 (vec (x.Q.derivative,0))) := by
  obtain ⟨ht,_,h,_,hα,ha,hb,_⟩ := he
  simp only [← extreme_data h hα ha hb,vec_data]
  exact (smooth_columns.continuous.tendsto _).comp ht

theorem outer_impossible {u : ℕ → Chart} {x : Chart} (hu : ∀ i, (u i).valid)
    (he : ExtremalLimit u x) {δ : ℝ} (hd : 0 < δ) {r : ℕ → ℝ}
    (hr : ∀ i, r i ∈ closed (u i).data (-1) ∧ δ ≤ |r i|) : False := by
  obtain ⟨l,σ,z,hl,hs,_,_,hz,hy⟩ :=
    polePassage (fun i => (u i).data) r (ratio ∘ u) x.Q δ (extreme_degree x)
      (PQ_ends x).2 hd (fun i => ⟨chart_degree _,hr i⟩)
      (extreme_convergence he) (ratio_limit he)
  let v := u ∘ l
  let f := fun i => reciprocal (v i).data (r (l i))
  let g := fun t => σ*Real.sqrt (z-2*x.Q.eval t)
  have hE : ExtremalLimit v x := extreme_subseq he hl
  obtain ⟨c,hc,hp⟩ := residual_limit hE
  have hh (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ i in atTop, ∀ t ∈ segment, |f i t-g t| < ε := by
    rw [segment_eq]
    exact (hy ε hε).mono fun _ hi _ ht => (hi _ ht).2.2
  have hn (i : ℕ) : r i ≠ 0 := abs_pos.mp (hd.trans_le (hr i).2)
  have hd' : ∀ᶠ i in atTop, ∀ t ∈ segment, 1+residual (v i) 3*f i t ≠ 0 := by
    rw [segment_eq]
    exact (hy 1 one_pos).mono fun _ hi _ ht =>
      ne_of_gt (lt_trans (by norm_num : (0:ℝ) < 1/2) (hi _ ht).2.1)
  have ht := error_limit hp (by unfold g; fun_prop : Continuous g) hh
    (fun i => rec_cont (hr (l i)).1 (hn _)) hd'
  obtain ⟨hv,hx,hEx,_,hα,_,_,hc',_⟩ := hE
  have hx' : x 1 ≠ 0 := by
    have h := extreme_n hx hEx
    intro h₀; rw [h₀] at h; norm_num at h
  have hi := ((tendsto_pi_nhds.mp hv 1).eventually (eventually_ne_nhds hx')).and hd'
  have h₀ : c*intL g = 0 := by
    have hlim : Tendsto (fun i => -2*(v i 7/(v i).delta)) atTop (𝓝 0) := by
      simpa using! (hc' 7 (by simp)).const_mul (-2)
    refine tendsto_nhds_unique_of_eventuallyEq ht hlim ?_
    filter_upwards [hi] with i hh
    exact residual_integral (v i) (hu _) hh.1 (r (l i)) (hr _).1 (hn _) hh.2
  have hσ : σ ≠ 0 := by rcases (show σ = 1 ∨ σ = -1 from hs) with rfl|rfl <;> norm_num
  dsimp only [g] at h₀
  rw [Radical.intL_scale] at h₀
  exact (mul_ne_zero hc (mul_ne_zero hσ (extreme_radical hx hEx hα hz))) h₀

theorem noOuter : NoOuter := by
  refine ⟨residual_eq,?_⟩
  intro u x hu he δ hδ
  by_contra h
  obtain ⟨l,hl,hbad⟩ := freq_subseq (not_eventually.mp h)
  push Not at hbad
  choose r hr hb using hbad
  exact outer_impossible (u := u ∘ l) (fun i => (hu _).1) (extreme_subseq he hl) hδ
    (r := r) (fun i => ⟨hr i,hb i⟩)

end
end SmalePugh.Proof.Cub
end

module

public import SmalePugh.Proof.Shrinking
import Mathlib.Tactic.Linarith

/-!
# A common disc and the extreme subsequence forced by seven zeros
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Cub
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Polynomial

theorem shrinking_subseq {p : ℕ → Pair} {k : ℕ} {l : ℕ → ℕ}
    (h : Shrinking p k) (hl : StrictMono l) : Shrinking (p ∘ l) k := by
  obtain ⟨s,hs,he⟩ := h
  exact ⟨s ∘ l,hs.comp hl.tendsto_atTop,hl.tendsto_atTop.eventually he⟩

theorem last_limit {u : ℕ → Chart} {y : Bundle} (hu : Tendsto (liftRay ∘ u) atTop (𝓝 y))
    (hy : Admissible y) (he : LastDirection y) : ExtremalLimit u y.1 := by
  have hx : Tendsto u atTop (𝓝 y.1) := hu.fst_nhds
  have hl := tendsto_pi_nhds.mp hx 2
  have hp := he.extreme.2.2.2.2
  have hn := hl.eventually (eventually_ne_nhds hp.ne')
  have hr : ∀ i, Tendsto (fun n => ray (u n) i) atTop (𝓝 (y.2 i)) :=
    tendsto_pi_nhds.mp hu.snd_nhds
  have hc {v : ℕ → ℝ} {c : ℝ}
      (hv : Tendsto (fun n => u n 2 * v n / (u n).delta) atTop (𝓝 c)) :
      Tendsto (fun n => v n / (u n).delta) atTop (𝓝 (c / y.1 2)) := by
    apply (hv.div hl hp.ne').congr'
    filter_upwards [hn] with n hn'
    rw [Pi.div_apply,div_right_comm,mul_div_cancel_left₀ _ hn']
  refine ⟨hx,hy.valid,he.extreme,hy.normalized,he.zero6,he.zero7,he.zero8,?_,
    y.2 3 / y.1 2,div_ne_zero he.beta hp.ne',hc (v := fun i => (u i).beta) (hr 3)⟩
  intro i hi
  simp only [mem_insert_iff,mem_singleton_iff] at hi
  rcases hi with rfl|rfl|rfl
  · simpa only [he.alpha,zero_div] using hc (v := fun n => u n 6) (hr 2)
  · rw [← he.a]; exact hr 1
  · rw [← he.b]; exact hr 0

theorem commonRadius : CommonRadius := by
  refine ⟨?_,?_⟩
  · obtain ⟨r,hr,hp⟩ := (common_disc.and (eventually_mem_set.mpr self_mem_nhdsWithin)).exists
    exact ⟨r,hp,hr⟩
  intro p hp hs
  obtain ⟨l,u,y,hl,h,hu,hy⟩ := extract_ray p hp
  have h₁ := divided_limit hu (fun i => (h i).1) (fun i => (h i).2.2)
    (mix_family y) (f := I) (mix_spec _)
  have h₂ := divided_limit hu (fun i => (h i).1) (fun i => (h i).2.2)
    (restored_family y) (f := DC) (restored_spec _)
  obtain ⟨r,hr,hr'⟩ := (h₁.and h₂).exists
  have hb : analyticOrderAt (restored y) 0 ≤ 8 := by rw [← restored_order]; exact mix_bound hy
  have hk := stable_mass (p := p ∘ l) (fun i => hp _) h hr' hb
  have h₇ : 7 ≤ analyticOrderAt (mix y) 0 := by
    rw [restored_order]; exact stable_upper (shrinking_subseq hs hl) hk
  have h₈ := high_eight hy h₇
  have h₈' := (restored_order y).symm.trans h₈
  refine ⟨l,u,y.1,mix y,restored y,r,hl,h,last_limit hu hy (high_direction hy h₇),
    hr,hr',h₈,h₈',?_⟩
  obtain ⟨s,ht,he⟩ := diagonal_eventually hk
  exact ⟨s,ht,he.mono fun _ h => ⟨h.1,(h.2.trans h₈').ge⟩⟩

end
end SmalePugh.Proof.Cub
end

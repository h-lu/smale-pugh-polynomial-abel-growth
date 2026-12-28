module

public import SmalePugh.Proof.StripPieces
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Composing uniform approximations in one field at the three ordered limits
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Compress
open Support Support.Flow Support.Lens Support.Compression Support.Planar
@[expose] public section

open Metric

theorem good_parameters : ∀ᶠ w in stages, 0 < w.1 ∧ 0 < w.2.1 ∧ Small w.2.2 :=
  ((limit_η (tendsto_id (x := stages))).eventually self_mem_nhdsWithin).and
    (((limit_e (tendsto_id (x := stages))).eventually self_mem_nhdsWithin).and
      ((limit_δ (tendsto_id (x := stages))).eventually small_event))

namespace Family
variable {p : Pair} {m n : ℕ} (P : Family m n p)
    {K : Set ℝ} {σ τ ε c : ℝ} {T : ℝ → ℝ} {i j k l r s : Bool}

def Response (τ σ : ℝ) (K : Set ℝ) (i j k l : Bool) (T : ℝ → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ w in stages, ∀ f g, (P.design τ w.1).realizes w.2.1 w.2.2 f g →
    ∀ a ∈ K, ∃ b, Portion f g m w.1 w.2.1 w.2.2 σ i j k l a b ∧ |b-T a| < ε

def Step (τ σ : ℝ) (i j k l : Bool) (c : ℝ) :=
  ∀ K : Set ℝ, IsCompact K → (∀ a ∈ K, 0 < σ*a) →
    P.Response τ σ K i j k l (fun a => c*a)

theorem Response.extend (hσ : σ ∈ signs) (hK : IsCompact K)
    (hT : ContinuousOn T K) (hp : ∀ a ∈ K, 0 < σ*T a) (hc : 0 < c)
    (hkl : k = true ∨ l = true) (h : P.Response τ σ K i j k l T)
    (h' : P.Step τ σ k l r s c) :
    P.Response τ σ K i j r s (fun a => c*T a) := by
  intro ε hε
  have hB := hK.image_of_continuousOn hT
  have ho : IsOpen {a : ℝ | 0 < σ*a} := isOpen_lt continuous_const (by fun_prop)
  obtain ⟨ρ,hρ,hi⟩ := hB.exists_cthickening_subset_open ho
    (image_subset_iff.mpr (fun a ha => hp a ha))
  have he := half_pos hε
  filter_upwards [good_parameters,h _ (lt_min hρ (div_pos he hc)),
    h' _ (hB.cthickening (r := ρ)) (fun _ h => hi h) _ he] with w hw ha hb f g hf a hmem
  obtain ⟨b,hb₁,hb₂⟩ := ha _ _ hf _ hmem
  rw [lt_min_iff] at hb₂
  have hu := mem_cthickening_of_dist_le b (T a) ρ (T '' K) (mem_image_of_mem T hmem)
    (by rw [Real.dist_eq]; exact hb₂.1.le)
  obtain ⟨d,hd,he'⟩ := hb _ _ hf _ hu
  refine ⟨d,hb₁.append hw.1 hw.2.1 hw.2.2 hσ hd hkl,?_⟩
  refine (abs_sub_le d (c*b) _).trans_lt ((add_lt_add he' ?_).trans_eq (add_halves ε))
  rw [← mul_sub,abs_mul,abs_of_pos hc,mul_comm]
  exact (lt_div_iff₀ hc).mp hb₂.2

theorem turn_step (hm : 1 ≤ m) (hmn : m ≤ n) (τ : ℝ) (hσ : σ ∈ signs) (o : Bool) :
    P.Step τ σ o (!o) o o (if o then factor σ τ else 1) := by
  intro K hK hp ε hε
  have ht : ∀ᶠ w in stages, ∀ f g, (P.design τ w.1).realizes w.2.1 w.2.2 f g →
      ∀ a ∈ K, ∀ right : Bool, ∃ b, Connection f g m w.1 w.2.1 w.2.2 σ right a b ∧
        |b-(if right then factor σ τ*a else a)| < ε := by
    simp only [stages,eventually_curry_iff]
    filter_upwards [self_mem_nhdsWithin] with η hη
    exact turnLimits _ _ _ _ _ _ _ hm hmn hη (P.fits hη) σ hσ K hK hp ε hε
  filter_upwards [ht,good_parameters] with w hw hg f g hf a ha
  obtain ⟨b,hb,hd⟩ := hw _ _ hf a ha o
  exact ⟨b,connecting_piece hg.2.2 hb,by simpa only [ite_mul,one_mul] using hd⟩

theorem outer_step (τ : ℝ) (hσ : σ ∈ signs) : P.Step τ σ true true false true 1 := by
  intro K hK hp ε hε
  rcases K.eq_empty_or_nonempty with rfl|hne
  · simp
  obtain ⟨a,ha,hm⟩ := hK.exists_isMinOn hne (show ContinuousOn (fun a => σ*a) K by fun_prop)
  filter_upwards [P.both τ hσ hK (hp _ ha) 1 hε] with w hw f g hf a ha
  simpa only [one_mul] using outer_piece hσ ((hw f g hf a ha).1 (hm ha))

end Family

end
end SmalePugh.Proof.Compress
end

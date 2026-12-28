module

public import SmalePugh.Proof.ActiveBand
import Mathlib.Tactic.Linarith

/-!
# Uniform realization of both legs in both orientations
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Compress
open Support Support.Flow Support.Lens Support.Compression Support.Planar
@[expose] public section

theorem finite_signs : signs.Finite := by simp [signs]

namespace Family
variable {p : Pair} {m n : ℕ} (P : Family m n p) (τ : ℝ)
  {b L ε σ : ℝ} {K : Set ℝ}

def Both (w : Stages) (σ : ℝ) (K : Set ℝ) (b L ε : ℝ) : Prop :=
  ∀ f g, (P.design τ w.1).realizes w.2.1 w.2.2 f g → ∀ a ∈ K,
    (b ≤ σ*a → Leg f g m w.1 w.2.1 w.2.2 σ a ε true (fun _ => a)) ∧
    ∀ h, Follows (active p) 0 1 a h →
      (∀ t ∈ Icc (0:ℝ) 1, |h t| ≤ L ∧ b ≤ σ*(h t-q p t)) →
      Leg f g m w.1 w.2.1 w.2.2 σ a ε false h

theorem both (hσ : σ ∈ signs) (hK : IsCompact K) (hb : 0 < b) (L : ℝ) (hε : 0 < ε) :
    ∀ᶠ w in stages, P.Both τ w σ K b L ε := by
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn (continuousOn_id' K)
  have hε' := half_pos hε
  filter_upwards [P.track τ hσ hb C true (lt_min hε hb),
      P.track τ hσ hb L false hε',
      (limit_η (tendsto_id (x := stages))).eventually self_mem_nhdsWithin,
      (limit_e (tendsto_id (x := stages))).eventually self_mem_nhdsWithin,
      (limit_δ (tendsto_id (x := stages))).eventually small_event,
      (limit_δ (tendsto_id (x := stages))).eventually (active_time p hb hε')]
    with w hout hin hη he hδ htime f g hf a ha
  let D := P.design τ w.1
  constructor
  · intro h
    obtain ⟨y,hy,hs⟩ := hout a (fun _ => a) (constant_reference p a) (fun s _ =>
      ⟨by simpa only [Real.norm_eq_abs] using hC a ha,by simpa [offset]⟩)
    refine D.realize_leg hη hσ he hδ hf hy (fun s ht => (hs s ht).2)
      (h := fun _ => a) ?_
    intro s ht
    have hd := (hs s ht).1
    rw [Real.dist_eq,lt_min_iff] at hd
    refine ⟨hd.1,fun _ => ?_⟩
    have hn : |σ*(y s-a)| < b := by rw [abs_mul,sign_abs hσ,one_mul]; exact hd.2
    linarith [(abs_lt.mp hn).1]
  · intro h hh hm
    obtain ⟨y,hy,hs⟩ := hin a _ (follows_reference hh) (fun s _ => hm _ (ideal_mem false s))
    refine D.realize_leg hη hσ he hδ hf hy (fun s ht => (hs s ht).2) (h := h) ?_
    intro s ht
    have hd := (hs s ht).1
    rw [Real.dist_eq,Function.comp_apply] at hd
    exact ⟨(abs_sub_le _ (h (ideal false s)) _).trans_lt
      ((add_lt_add hd (htime σ hσ a h hh (fun t ht => (hm t ht).2) s)).trans_eq
        (add_halves ε)),by simp⟩

end Family

theorem bothLegs : BothLegs := by
  intro p τ d n m hp hm hmn hd K b L ε hK hb _ hε
  let P := (family_exists hp hm hmn hd).some
  have he : ∀ᶠ w in stages, ∀ σ ∈ signs, P.Both τ w σ K b L ε :=
    (eventually_all_finite finite_signs).mpr fun σ hσ => P.both τ hσ hK hb L hε
  simp only [stages,eventually_curry_iff] at he
  filter_upwards [he,P.approx hε,self_mem_nhdsWithin] with η hη hε' hpos
  refine ⟨P.Q.poly η,P.A.poly η,P.fits hpos,hε',?_⟩
  filter_upwards [hη] with e he
  filter_upwards [he] with δ hδ f g hf σ hσ
  exact hδ σ hσ f g hf

end
end SmalePugh.Proof.Compress
end

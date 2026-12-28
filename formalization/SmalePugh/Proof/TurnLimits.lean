module

public import SmalePugh.Proof.TurnRealization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Uniform transitions at both endpoints of the strip
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Compress
open Support Support.Flow Support.Lens Support.Compression Support.Planar
@[expose] public section

open Turn

namespace Design
variable (D : Design) {σ ε : ℝ} {n : ℕ} {K : Set ℝ}

theorem turns (hη : 0 < D.η) (hf : Fits D.m n D.η D.Q D.A) (hσ : σ ∈ signs)
    (hK : IsCompact K) (hp : ∀ a ∈ K, 0 < σ*a) (hε : 0 < ε) (o : Bool) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ f g, D.realizes e δ f g →
      ∀ a ∈ K, ∃ b, Connection f g D.m D.η e δ σ o a b ∧
        |b - (if o then factor σ D.τ * a else a)| < ε := by
  obtain ⟨C,_,hq⟩ := D.endQ_bound hf o σ
  let l := tilt o σ D.τ
  have hu : ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ a ∈ K,
      Trials o l C e ε (σ*a) (goal o σ D.τ (σ*a)) := by
    apply filter_uniform hK
    intro a ha
    exact trials o σ D.τ C hε tendsto_fst (tendsto_snd.const_mul σ) (hp _ ha)
  filter_upwards [hu,mild_event l C,self_mem_nhdsWithin] with e ht hm he
  obtain ⟨B,hB,hi,hr⟩ := compact_sweep hK ht
  filter_upwards [D.secure_uniform hη o hσ he hB hi hq,small_event] with δ hs hδ f g hg a ha
  obtain ⟨t,x,hx⟩ := D.trip_exists hη hδ hm (ht _ ha) (fun r h => hs r (hr _ ha h))
  exact D.realize_turn hη hσ he hδ hg (ht _ ha).input hx

end Design

theorem turnLimits : TurnLimits := by
  intro n m μ τ η Q A _ _ hη hf σ hσ K hK hp ε hε
  let D : Design := ⟨μ,τ,m,η,Q,A⟩
  have hu := D.turns hη hf hσ hK hp hε
  filter_upwards [hu true,hu false] with e hr hl
  filter_upwards [hr,hl] with δ h₁ h₂ f g hg a ha o
  cases o
  · exact h₂ f g hg a ha
  exact h₁ f g hg a ha

end
end SmalePugh.Proof.Compress
end

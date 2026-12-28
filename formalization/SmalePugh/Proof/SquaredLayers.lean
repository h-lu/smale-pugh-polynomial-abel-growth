module

public import SmalePugh.Proof.SiteControl
public import SmalePugh.Proof.PrimitivePoly
import Mathlib.Tactic.Linarith

/-!
# Passage estimates for actual squared reference paths
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Nodes
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Generic Kinetics Gaps Polynomial Real

theorem layers_of_squares {n q : ℕ} {s : Sites} {D : Tag → ℝ}
    (p : Data false n q) (i : Bool) (hd : Across D)
    {pair : ℝ → Pair} {L τ W : ℝ → ℝ} {U : ℝ → ℝ → ℝ} {H : ℝ → ℝ}
    (hL : ∀ᶠ δ in pointFilter, 0 < L δ) (hW : ∀ᶠ δ in pointFilter, 0 < W δ)
    (hU : ∀ᶠ δ in pointFilter, Reference (pair δ) (sgn i) (U δ))
    {G : ℝ → ℝ → ℝ} (he : ∀ δ t, G δ t = -2*sgn i*(pair δ).2.eval t)
    (ht : ∀ u, Beyond (s.x u) τ G U)
    (hv : ∀ j, LocalLimit pointFilter
      (fun δ v => δ*G δ (readAt (s.x (i,j)) δ v)/L δ) (fun _ => D (i,j)))
    (ha : ∀ j, LocalLimit pointFilter (fun δ => rescaled (U δ) (s.x (i,j)) δ (L δ))
      (fun v => (localQ p D (i,j)).eval v ^ 2))
    (hi : ∀ j, ∃ b : ℝ, 0 < b ∧ LocalLimit pointFilter
      (fun δ => rescaled (U δ) (s.x (!i,j)) δ (W δ)) (fun _ => b))
    (hg : ∀ j, LocalLimit pointFilter
      (fun δ v => δ*G δ (readAt (s.x (!i,j)) δ v)/W δ) (fun _ => 0))
    (hu : LocalLimit pointFilter U H)
    (hh : ∀ t ∈ unitSeg, (∀ u, t ≠ s.x u) → 0 < H t)
    (hx : LocalLimit pointFilter G (fun _ => 0)) :
    Layers pointFilter id s D p.Q i (fun δ => Generic.speed (pair δ) (sgn i) (L δ))
      (fun δ => height (U δ) (L δ)) := by
  have he' : (fun δ => Generic.speed (pair δ) (sgn i) (L δ)) = fun δ t => G δ t/L δ :=
    funext fun δ => funext fun t => by rw [Generic.speed,he]
  rw [he']
  refine ⟨tendsto_id,profiles p,hd,?_,fun u => (ht u).tail hL,?_,?_,?_,?_⟩
  · filter_upwards [hU,hL] with δ hd' hl
    refine ⟨?_,(Scalar.on_segment zero_le_one hd'.law).1.sqrt.div_const _,
      fun _ _ => div_nonneg (sqrt_nonneg _) hl.le⟩
    simp only [he]
    fun_prop
  · intro j
    simpa only [Kinetics.peak,id_eq,mul_div_assoc] using! hv j
  · intro j
    simpa only [localQ,eval_tilt] using
      Gaps.shape (U := U) hL (ha j) (localQ_pos p D (i,j))
  · intro j
    obtain ⟨b,hb,hi'⟩ := hi j
    exact inactive_site hL hW hi' (fun _ => hb) (hg j)
  intro t ht' hn
  exact exterior_site hL (hu t) (hh t ht' hn) (hx t)

end
end SmalePugh.Proof.Nodes
end

module

public import SmalePugh.Proof.OuterPatterns
public import SmalePugh.Proof.InnerPatterns
import Mathlib.Tactic.Linarith

/-!
# A common choice of perturbation and normalization for all four counts
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Scales
open SmalePugh.Support
@[expose] public section


open Generic Nodes Kinetics Gaps Support.Growth Real

variable {r R r₀ R₀ : ℝ}

theorem simultaneous (d : Construction) (h : Margins d.b.H r R r₀ R₀ d.Z) :
    ∃ p : Pair, DegreeLE p d.deg ∧ Normalized p ∧ ∀ σ ∈ signs,
      (d.L:ℕ∞) ≤ (small p σ r).encard ∧ (↑(2^d.n-1 : ℕ) : ℕ∞) ≤ (large p σ R).encard := by
  obtain ⟨a⟩ := d.choose
  have hb : ∀ᶠ δ in pointFilter, ∀ i, Pattern (a.pair δ) (inner (sgn i) r₀) d.L ∧
      Pattern (a.pair δ) (outer (sgn i) R₀) (2^d.n-1) :=
    eventually_all.mpr fun i =>
      (a.small_patterns i h.inner h.high).and (a.large_patterns i h.outer h.low)
  obtain ⟨δ,ht,hp,hr,hR⟩ := (hb.and ((a.scale.eventually (lt_mem_nhds h.pos)).and
    (((a.scale.mul_const r₀).eventually (gt_mem_nhds h.small)).and
    ((a.scale.mul_const R₀).eventually (lt_mem_nhds h.large))))).exists
  exact normalize_brackets (a.degree δ) hp hr hR h.outer (for_signs ht)

theorem paired {m k L n q : ℕ} (p : Data false n q) (hq : q ≤ m)
    (hc : L+1+(2*k+1)+5 ≤ 2*(k*width m)) (hr : 0 < r) (hR : r < R) :
    ∃ a : Pair, DegreeLE a (k*width m+60*m) ∧ Normalized a ∧ ∀ σ ∈ signs,
      (L:ℕ∞) ≤ (small a σ r).encard ∧ (↑(2^n-1 : ℕ) : ℕ∞) ≤ (large a σ R).encard := by
  obtain ⟨b,r₀,R₀,Z,h,hi⟩ := prepare (m := m) (by have := p.length; omega) k hr hR
  obtain ⟨sm⟩ := make_samples hi h.lower hc
  exact simultaneous ⟨m,k,L,n,q,Z,h.lower,b,sm,p,hq⟩ h

end
end SmalePugh.Proof.Scales
end

module

public import SmalePugh.Proof.SecondPatterns
import Mathlib.Tactic.Linarith

/-!
# One growth exponent for simultaneous positive and negative sign prescriptions
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Second
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Kinetics Generic Gaps Nodes Polynomial Real

theorem prescribed_B {g : Polynomial ℝ} (hg : ChangesSign g) :
    ∃ M : ℕ, 0 < M ∧ ∀ n q : ℕ, Data false n q →
    ∃ A : Polynomial ℝ, A.natDegree ≤ M*(q+2) ∧
      (↑(2^n-1 : ℕ) : ℕ∞) ≤ (branch (A,g) (-1)).encard ∧
      ∃ z ∈ branch (A,g) 1, RationalGraph (A,g) z ∧
        (↑(2^n-1 : ℕ) : ℕ∞) ≤ (below (A,g) z).encard := by
  obtain ⟨s,y,h⟩ := marked_sites hg
  obtain ⟨k,hk⟩ := h.background
  obtain ⟨m₀,hm₀⟩ := eventually_atTop.mp hk
  let K := (24+k)*(3+m₀)+(g.natDegree+4)
  refine ⟨2*K,by unfold K; positivity,?_⟩
  intro n q p
  let m := (3+m₀)*(q+2)
  have ht : 3*(q+2)+m₀ ≤ m := by
    unfold m
    rw [add_mul]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (by omega)) _
  obtain ⟨b,hb,hb'⟩ := hm₀ m (by omega)
  let d : Design g n q m := ⟨s,p,b,by omega,directions h⟩
  obtain ⟨v,hv,he⟩ := d.match_shots
  let a : Matched d := ⟨v,hv,he⟩
  obtain ⟨δ,hp,h₁,h₂⟩ := a.patterns.exists
  obtain ⟨Q,_,hd,_,hq,hr,hplus,hminus⟩ := with_B hg hp h₁ h₂
  refine ⟨_,hd.trans ?_,hminus,_,hq,hr,hplus⟩
  have hw : K * (q+2) = 24*m + m*k + (g.natDegree+4)*(q+2) := by
    unfold K m
    ring
  rw [mul_assoc,hw]
  have hl : g.natDegree + 2*q + 2 ≤ (g.natDegree+4)*(q+2) := by
    rw [add_mul, Nat.mul_add g.natDegree]
    omega
  refine Nat.mul_le_mul_left 2 (max_le ?_ (by omega))
  exact (natDegree_C_mul_le _ _).trans
    ((d.degree hb hb' δ (a.v δ)).trans (by omega))

theorem prescriptions :
    ∃ c : ℝ, 0 < c ∧ ∀ g : Polynomial ℝ, ChangesSign g →
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      (∃ B : Polynomial ℝ, B.natDegree ≤ d ∧ (∫ t in (0 : ℝ)..1, B.eval t) = 0 ∧
        ∀ σ ∈ signs, growth c d < (branch (g,B) σ).encard) ∧
      (∃ A : Polynomial ℝ, A.natDegree ≤ d ∧
        growth c d < (branch (A,g) (-1)).encard ∧
        ∃ z ∈ branch (A,g) 1, RationalGraph (A,g) z ∧ growth c d < (below (A,g) z).encard) := by
  obtain ⟨c,hc,hh⟩ := degree_profiles
  refine ⟨c,hc,fun g hg => eventually_atTop.mp ?_⟩
  obtain ⟨M,hM,h₁⟩ := prescribed_A hg
  obtain ⟨N,hN,h₂⟩ := prescribed_B hg
  filter_upwards [hh (max M N) (by omega)] with d hd
  obtain ⟨n,hn,he,hp⟩ := hd
  obtain ⟨q,hq,⟨p⟩⟩ := hp true
  obtain ⟨B,hB,h₀,_,hb⟩ := h₁ _ _ hn p
  obtain ⟨k,hk,⟨u⟩⟩ := hp false
  obtain ⟨A,hA,ha,z,hz,hr,hb'⟩ := h₂ _ _ u
  exact ⟨⟨B,hB.trans ((Nat.mul_le_mul_right _ (le_max_left _ _)).trans hq),
    h₀,fun σ hs => he.trans_le (hb σ hs)⟩,A,
    hA.trans ((Nat.mul_le_mul_right _ (le_max_right _ _)).trans hk),
    he.trans_le ha,z,hz,hr,he.trans_le hb'⟩

end
end SmalePugh.Proof.Second
end

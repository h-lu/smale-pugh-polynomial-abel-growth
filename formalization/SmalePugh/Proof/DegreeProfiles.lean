module

public import SmalePugh.Proof.FirstPrescription
public import SmalePugh.Proof.LengthConversion
import Mathlib.Tactic.Linarith

/-!
# A common exponent for profiles of either kernel and arbitrary fixed overhead
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Nodes
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Kinetics Generic Fusion Real

theorem estimate_degree {m q d : ℕ} {y : ℝ} (hq : 4 ≤ q) (hy : (q:ℝ) ≤ 2*y)
    (hd : 4*(m:ℝ)*y ≤ d) : m*(q+2) ≤ d := by
  have hh : (q:ℝ)+2 ≤ 4*y := by linarith [(show (4:ℝ) ≤ q by exact_mod_cast hq)]
  have h : (m:ℝ)*((q:ℝ)+2) ≤ d := by
    linarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  exact_mod_cast h

theorem degree_profiles :
    ∃ c : ℝ, 0 < c ∧ ∀ M : ℕ, 0 < M →
    ∀ᶠ d : ℕ in atTop, ∃ n : ℕ, 0 < n ∧ growth c d < ↑(2^n-1 : ℕ) ∧
      ∀ first : Bool, ∃ q, M*(q+2) ≤ d ∧ Nonempty (Data first n q) := by
  obtain ⟨C,hC,he⟩ := positive_profiles
  obtain ⟨n₀,h₀⟩ := eventually_atTop.mp he
  obtain ⟨a,ha,hu⟩ := degree_conversion C hC
  have hl : 0 < a * log 2 := mul_pos ha (log_pos (by norm_num))
  refine ⟨_,half_pos hl,?_⟩
  intro M hM
  filter_upwards [hu _ (half_pos hl) (half_lt_self hl) (4*M) (by positivity) (n₀+1)]
    with d hd
  obtain ⟨hn,hb,hg⟩ := hd
  refine ⟨size a d,by omega,hg,fun first => ?_⟩
  obtain ⟨q,hq,hv,hq',hh⟩ := h₀ (size a d) (by omega) first
  exact ⟨q,estimate_degree hq hq' hb,data_exists hq hv hh⟩

theorem first_growth :
    ∃ c : ℝ, 0 < c ∧ ∀ g : Polynomial ℝ, ChangesSign g →
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      ∃ B : Polynomial ℝ, B.natDegree ≤ d ∧ (∫ t in (0:ℝ)..1, B.eval t) = 0 ∧
        ∀ σ ∈ signs, growth c d < (branch (g,B) σ).encard := by
  obtain ⟨c,hc,he⟩ := degree_profiles
  refine ⟨c,hc,fun g hg => eventually_atTop.mp ?_⟩
  obtain ⟨M,hM,h⟩ := prescribed_A hg
  filter_upwards [he M hM] with d hd
  obtain ⟨n,hn,hg',hh⟩ := hd
  obtain ⟨q,hq,⟨p⟩⟩ := hh true
  obtain ⟨B,hB,h₀,_,h₁⟩ := h n q hn p
  exact ⟨B,hB.trans hq,h₀,fun σ hσ => hg'.trans_le (h₁ σ hσ)⟩

end
end SmalePugh.Proof.Nodes
end

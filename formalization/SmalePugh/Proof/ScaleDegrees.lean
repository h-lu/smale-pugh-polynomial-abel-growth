module

public import SmalePugh.Proof.ScaleCounts
import Mathlib.Tactic.Linarith

/-!
# Fitting the profile degree and all interpolation rows in one degree budget
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Scales
open SmalePugh.Support
@[expose] public section


open Nodes Kinetics Fusion Support.Growth Real

theorem root_profiles :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ d : ℕ in atTop,
      ∃ n q : ℕ, q ≤ Nat.sqrt d ∧ growth c d < ↑(2^n-1 : ℕ) ∧ Nonempty (Data false n q) := by
  obtain ⟨C,hC,he⟩ := positive_profiles
  obtain ⟨n₀,h₀⟩ := eventually_atTop.mp he
  obtain ⟨a,ha,hu⟩ := degree_conversion (2*C) (by positivity)
  have hl : 0 < a * log 2 := mul_pos ha (log_pos (by norm_num))
  refine ⟨_,half_pos hl,?_⟩
  filter_upwards [hu _ (half_pos hl) (half_lt_self hl) 4 (by norm_num) n₀] with d hd
  obtain ⟨hn,hb,hg⟩ := hd
  obtain ⟨q,hq,hv,hq',hh⟩ := h₀ (size a d) hn false
  refine ⟨size a d,q,Nat.le_sqrt.mpr ?_,hg,data_exists hq hv hh⟩
  have ht : (q:ℝ)*q ≤ d := by
    refine (mul_self_le_mul_self (Nat.cast_nonneg _) hq').trans ?_
    rw [mul_assoc 2,two_mul,Real.exp_add] at hb
    convert hb using 1
    ring
  exact_mod_cast ht

theorem ranks_fit (d : ℕ) (hd : 10000 ≤ d) :
    ∃ k : ℕ, k*width d.sqrt + 60*d.sqrt ≤ d ∧
      ⌈2*(d:ℝ)-140*√d⌉₊ + 1 + (2*k+1) + 5 ≤ 2*(k*width d.sqrt) := by
  let m := d.sqrt
  let k := (d-60*m)/width m
  have hm : 100 ≤ m := Nat.le_sqrt.mpr hd
  have hl : 100*m ≤ d := (Nat.mul_le_mul_right _ hm).trans (Nat.sqrt_le d)
  have hb : k*width m ≤ d-60*m := Nat.div_mul_le_self _ _
  have hu : d-60*m < k*width m + width m := by
    have h := Nat.lt_mul_div_succ (d-60*m) (show 0 < width m by unfold width; omega)
    rw [mul_comm (width m),Nat.add_mul,one_mul] at h
    exact h
  have hk : k ≤ m := by
    apply Nat.le_of_lt_succ
    refine (Nat.div_lt_iff_lt_mul (show 0 < width m by unfold width; omega)).mpr ?_
    exact (Nat.sub_le d _).trans_lt ((Nat.lt_succ_sqrt d).trans_le
      (Nat.mul_le_mul_left _ (show m+1 ≤ width m by unfold width; omega)))
  have hs : (m:ℝ) ≤ √d := by
    apply le_sqrt_of_sq_le
    rw [sq]; exact_mod_cast Nat.sqrt_le d
  have hc : ⌈2*(d:ℝ)-140*√d⌉₊ ≤ 2*d-140*m := by
    rw [Nat.ceil_le,Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat]
    linarith
  refine ⟨k,?_,?_⟩
  · change k*width m + 60*m ≤ d
    omega
  change _ ≤ 2*(k*width m)
  unfold width at hb hu ⊢
  omega


theorem two_scales :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
    ∀ r R : ℝ, 0 < r → r < R →
    ∃ p : Pair, DegreeLE p d ∧ Normalized p ∧ ∀ σ ∈ signs,
      (⌈2 * (d : ℝ) - C * √d⌉₊ : ℕ∞) ≤ (small p σ r).encard ∧
      growth c d < (large p σ R).encard := by
  obtain ⟨c,hc,hh⟩ := root_profiles
  refine ⟨c,140,hc,by norm_num,eventually_atTop.mp ?_⟩
  filter_upwards [hh,eventually_ge_atTop 10000] with d hp hd
  obtain ⟨n,q,hq,hg,⟨p⟩⟩ := hp
  obtain ⟨k,hk,he⟩ := ranks_fit d hd
  intro r R hr hR
  obtain ⟨u,hu,hn,hs⟩ := paired p hq he hr hR
  exact ⟨u,⟨hu.1.trans hk,hu.2.trans hk⟩,hn,fun σ hσ =>
    ⟨(hs σ hσ).1,hg.trans_le (hs σ hσ).2⟩⟩


end
end SmalePugh.Proof.Scales
end

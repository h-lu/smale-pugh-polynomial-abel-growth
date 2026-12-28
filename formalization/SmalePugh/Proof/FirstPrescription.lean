module

public import SmalePugh.Proof.FirstLayers
import Mathlib.Tactic.Linarith

/-!
# Both signs at a prescribed cubic coefficient and zero quadratic mean
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Nodes
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Polynomial Kinetics Generic Real

variable {n q : ℕ} {s : Sites} (p : Data true n q) (f : Bumps s)
  {g : Polynomial ℝ} {y : Bool → ℝ}

def firstPair (g : Polynomial ℝ) (δ : ℝ) : Pair :=
  (g,firstB (twin p f (firstD g s) true δ) δ⁻¹ 1)

theorem firstPair_mean (g : Polynomial ℝ) (δ : ℝ) :
    (∫ t in (0:ℝ)..1, (firstPair p f g δ).2.eval t) = 0 := by
  let T := twin p f (firstD g s) true δ
  change (∫ t in (0:ℝ)..1, (firstB T δ⁻¹ 1).eval t) = 0
  simp only [firstB,eval_mul,eval_C,intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => T.hasDerivAt t)
    (T.derivative.continuous.intervalIntegrable _ _),twin_ends p f (firstD g s) true δ,
    sub_self,mul_zero]

theorem firstPair_degree (g : Polynomial ℝ) (δ : ℝ) :
    (firstPair p f g δ).2.natDegree ≤ (13+4*f.separator.natDegree)*(q+2) :=
  (natDegree_C_mul_le _ _).trans ((natDegree_derivative_le _).trans
    ((Nat.sub_le _ _).trans (twin_degree _ _ _ _ _)))

theorem pair_agreement (g : Polynomial ℝ) (δ : ℝ) (i : Bool) :
    firstPair p f g δ = (g,firstB (twin p f (firstD g s) i δ) δ⁻¹ (sgn i)) := by
  cases i
  · have hh := congrArg derivative (twin_sum p f (firstD g s) δ)
    rw [map_add,derivative_C] at hh
    simp only [firstPair,firstB,sgn,Bool.false_eq_true,ite_false,neg_neg,neg_div,map_neg,
      neg_mul,← mul_neg]
    rw [neg_eq_iff_add_eq_zero.mpr hh]
  rfl

theorem first_ready (g : Polynomial ℝ) (i : Bool) :
    Ready (𝓝[>] 0) (firstPair p f g)
      (fun δ => kernelField true (firstSpeed g δ) (twin p f (firstD g s) i δ).eval)
      (fun δ => firstX (twin p f (firstD g s) i δ) δ⁻¹ (sgn i)) (-sgn i)
      (fun _ => outer (sgn i) 0) := by
  have hh := twin_nonneg p f (firstD g s) i
  constructor
  · filter_upwards [hh,self_mem_nhdsWithin] with δ hδ h₀
    rw [pair_agreement _ _ _ _ i]
    exact ⟨first_chart g (inv_pos.mpr h₀) (sgn_mem i) hδ (twin_ends _ _ _ _ _),rfl⟩
  intro M
  filter_upwards [hh,self_mem_nhdsWithin] with δ hδ h₀ z hz
  exact first_slot (inv_pos.mpr h₀) (sgn_mem i) (hδ _ (left_mem_Icc.mpr zero_le_one)) hz.1

theorem first_patterns (h : Marks g s y) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ σ ∈ signs, Pattern (firstPair p f g δ) (outer σ 0) (2^n-1) := by
  have hh := eventually_all.mpr fun i =>
    (first_layers p f h i).pattern p.alt (first_ready p f g i)
  exact hh.mono fun _ hi => for_signs hi

theorem prescribed_A (hg : ChangesSign g) :
    ∃ M : ℕ, 0 < M ∧ ∀ n q : ℕ, 0 < n → Data true n q →
    ∃ B : Polynomial ℝ, B.natDegree ≤ M*(q+2) ∧ (∫ t in (0:ℝ)..1, B.eval t) = 0 ∧
      0 ∈ isolated (g,B) 0 ∧ ∀ σ ∈ signs, (↑(2^n-1 : ℕ) : ℕ∞) ≤ (branch (g,B) σ).encard := by
  obtain ⟨s,y,h⟩ := marked_sites hg
  obtain ⟨f⟩ := has_bumps s
  refine ⟨13+4*f.separator.natDegree+(g.natDegree+2),by omega,?_⟩
  intro n q hn p
  obtain ⟨δ,hδ⟩ := (first_patterns p f h).exists
  obtain ⟨B,hd,hh⟩ := with_A hg (firstPair_mean p f g δ)
    (Nat.sub_pos_of_lt (Nat.one_lt_two_pow hn.ne')) hδ
  refine ⟨B,hd.trans (max_le ?_ ?_),hh⟩
  · exact (firstPair_degree _ _ _ _).trans (Nat.mul_le_mul_right _ (by omega))
  apply Nat.le_trans _ (Nat.le_mul_of_pos_right _ (by omega : 0 < q+2))
  omega

end
end SmalePugh.Proof.Nodes
end

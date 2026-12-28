module

public import SmalePugh.Proof.SignedStrips
import Mathlib.Tactic.Linarith

/-!
# Simultaneous hyperbolic counts with a prescribed coefficient
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Generic
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Polynomial

variable {g P B : Polynomial ℝ} {n : ℕ}

theorem mean_window (g B : Polynomial ℝ) (s : ℝ) :
    (∫ t in (0:ℝ)..1, (line B (window g).derivative s).eval t) =
    ∫ t in (0:ℝ)..1, B.eval t := by
  simp only [line,eval_add,eval_mul,eval_C]
  rw [intervalIntegral.integral_add (B.continuous.intervalIntegrable _ _)
    (((window g).derivative.continuous.intervalIntegrable _ _).const_mul s),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => (window g).hasDerivAt t) ((window g).derivative.continuous.intervalIntegrable _ _)]
  simp [window]

theorem with_A (hg : ChangesSign g) (hB : (∫ t in (0:ℝ)..1, B.eval t) = 0)
    (hn : 0 < n) (h : ∀ σ ∈ signs, Pattern (g,B) (outer σ 0) n) :
    ∃ Q : Polynomial ℝ, Q.natDegree ≤ max B.natDegree (g.natDegree+2) ∧
      (∫ t in (0:ℝ)..1, Q.eval t) = 0 ∧ 0 ∈ isolated (g,Q) 0 ∧
      ∀ σ ∈ signs, (n:ℕ∞) ≤ (branch (g,Q) σ).encard := by
  have h₀ : ∀ σ ∈ signs, Pattern (preserveA g B 0) (outer σ 0) n := by
    simpa [preserveA] using h
  have he := (show signs.Finite by simp [signs]).eventually_all.mpr
    fun σ hs => (h₀ σ hs).near (preserveA_family _ _)
  obtain ⟨s,hs,hp⟩ := ((preserveA_family g B).regular.and_eventually
    (he.filter_mono nhdsWithin_le_nhds)).exists
  have hh (σ : ℝ) (hσ : σ ∈ signs) : (n:ℕ∞) ≤ (branch (preserveA g B s) σ).encard := by
    rw [← hits_outer]
    exact (hp σ hσ).count fun x hx hc => preserveA_hyperbolic hg hs hc
      (right_ne_zero_of_mul (show 0 < σ*x from hx).ne')
  refine ⟨_,(line_degree _ _ _).trans (max_le_max le_rfl
    ((natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans (window_degree g)))),
    (mean_window _ _ _).trans hB,?_,hh⟩
  obtain ⟨x,hx,_⟩ := (le_encard_iff_exists_fin_injective _ _).mp
    (hh 1 (by simp [signs]))
  change 0 ∈ isolated (preserveA g B s) 0
  rw [noncenter_isolated (hyperbolic_noncenter (hx ⟨0,hn⟩).2)]
  exact closed_zero _ _

theorem with_B (hg : ChangesSign g) (hp : PositiveLoop P)
    (hpp : Pattern (RationalPair g P) (lower (base P)) n)
    (hpm : Pattern (RationalPair g P) (outer (-1) 0) n) :
    ∃ Q : Polynomial ℝ, PositiveLoop Q ∧ let p := RationalPair g Q
      p.1.natDegree ≤ 2 * max P.natDegree (g.natDegree+2) ∧ 0 ∈ isolated p 0 ∧
      base Q ∈ branch p 1 ∧ RationalGraph p (base Q) ∧
      (n:ℕ∞) ≤ (below p (base Q)).encard ∧ (n:ℕ∞) ≤ (branch p (-1)).encard := by
  rw [← preserveB_zero g P] at hpp hpm
  have h := preserveB_family g P
  have he := (reference_near hg hp).filter_mono (nhdsGT_le_nhdsNE _)
  obtain ⟨s,hs,⟨hq,_,hd,hb,hr⟩,hp,hm⟩ := (h.regular.and_eventually (he.and
    (((hpp.near h).and (hpm.near h)).filter_mono nhdsWithin_le_nhds))).exists
  refine ⟨line P (window g) s,hq,?_⟩
  dsimp only
  rw [line_base,← show preserveB g P s = RationalPair g (line P (window g) s) from rfl]
  refine ⟨?_,by rw [noncenter_isolated (hyperbolic_noncenter hb.2)]; exact closed_zero _ _,
    hb,hr,?_,?_⟩
  · simp only [preserveB,RationalPair]
    apply natDegree_mul_le.trans
    rw [natDegree_neg,two_mul]
    exact Nat.add_le_add hd ((natDegree_add_le _ _).trans (max_le
      ((natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans hd)) (by omega)))
  · rw [← hits_lower hb.2.1]
    exact hp.count (fun x hx hc => preserveB_hyperbolic hg hs hq hc hx.1.ne'
      (by rw [line_base]; exact hx.2))
  · rw [← hits_outer]
    apply hm.count
    intro x hx hc
    have hx' : x < 0 := by simpa using (show 0 < -1*x from hx)
    exact preserveB_hyperbolic hg hs hq hc hx'.ne (hx'.trans (base_pos hq))

end
end SmalePugh.Proof.Generic
end

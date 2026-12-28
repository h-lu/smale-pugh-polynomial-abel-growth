module

public import SmalePugh.Proof.RationalReference
import Mathlib.Tactic.Linarith

/-!
# Transversality below the reference graph on both sides of zero
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Generic
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Arc Polynomial

variable {g P : Polynomial ℝ} {s x : ℝ}

theorem below_pos (hp : PositiveLoop P) (hx : x ∈ closed (RationalPair g P) 0)
    (hb : x < base P) {U : Band}
    (hU : IVP (lift (RationalPair g P).1) (lift g) x U) (t : Index) :
    0 < 1 - lift P t * U t := by
  have hl := strict_path_order hx.1 (reference_closed g hp).1 hb t.2
  rw [reference_path g hp t.2,← hU.path_eq (p := RationalPair g P) t,← one_div] at hl
  exact sub_pos.mpr ((mul_comm _ _).trans_lt ((lt_div_iff₀ (positive_at hp t.2)).mp hl))

theorem preserveB_hyperbolic (hg : ChangesSign g) (h : RegularAt (preserveB g P) s)
    (hp : PositiveLoop (line P (window g) s))
    (hx : x ∈ closed (preserveB g P s) 0) (hn : x ≠ 0)
    (hb : x < base (line P (window g) s)) : Hyperbolic (preserveB g P s) 0 x := by
  apply h x hx
  let H := line P (window g) s
  obtain ⟨U,V,hU,hV,hv,he⟩ := (preserveB_family g P).variation hx.1
    (preserveB_deriv g P s) (hasDerivAt_const s (lift g))
  have hc := correctB hU.2 hv (lift_rate (window g)) (lift_rate H)
  let T := const 0 1 (-x)
  let F := T * -(lift (window g)*lift g*U^3*(1-lift H*U))
  have hd : Rate (T * (V+lift H * lift (window g) * U^3))
      (linear (lift (preserveB g P s).1) (lift g) U *
       (T * (V+lift H * lift (window g) * U^3)) + F) :=
    ((rate_const (-x)).mul hc).congr (by simp only [F,T,H,preserveB,RationalPair]; ring)
  have hf (t : Index) : ∃ c > 0, F t = (lift (window g)*lift g) t * c := by
    have h₁ : 0 < x * U t := by
      rw [hU.path_eq (p := preserveB g P s) t]
      exact solves_sign (path_solves hx.1) hn t.2
    refine ⟨x * U t * U t ^ 2 * (1-lift H t * U t),
      mul_pos (mul_pos h₁ (sq_pos_of_ne_zero (state_ne hU hn t))) (below_pos hp hx hb hU t),?_⟩
    simp only [F,T,ContinuousMap.mul_apply,ContinuousMap.neg_apply,ContinuousMap.sub_apply,
      ContinuousMap.one_apply,ContinuousMap.pow_apply,const_apply]
    ring
  obtain ⟨h₀,t,ht⟩ := window_weight hg
  have hi := finish_pos (by simp [hV,-lift_eval]) hd (by
    intro u
    obtain ⟨c,hc,he⟩ := hf u
    rw [he]
    exact mul_nonneg (h₀ u) hc.le) (by
      obtain ⟨c,hc,he⟩ := hf t
      exact ⟨t,he.symm ▸ mul_pos ht hc⟩)
  rw [he]
  intro hz
  simp [-lift_eval,hz] at hi

end
end SmalePugh.Proof.Generic
end

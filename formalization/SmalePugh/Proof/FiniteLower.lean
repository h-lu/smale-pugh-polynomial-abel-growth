module

public import SmalePugh.Proof.AlternatingShots
public import SmalePugh.Proof.PullTime
import Mathlib.Tactic.Linarith

/-!
# One positive perturbation yields both lower bounds and an isolated zero
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Sample
open SmalePugh.Support
@[expose] public section

open Polynomial Moments


theorem shots_eventually {q : Pair} {v : ℤ} {s : ℕ} (he : ends (-1) q.1)
    (hs : ∀ i ≤ s, allowed (-1) q (node i) ∧ 0 < signAt v i * radical (-1) q (node i))
    {σ : ℝ} (hσ : σ^2 = 1) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), Shots (perturb q ε) (-1) σ v s := by
  unfold Shots
  apply (eventually_all_finite (finite_Iic s)).mpr
  intro i hi
  obtain ⟨hu,hv⟩ := hs i hi
  have hr : (σ*radius i)^2 = node i := by
    rw [mul_pow,hσ,one_mul,radius,Real.sq_sqrt (node_pos i).le]
  exact Variation.sign_transfer (by norm_num) he hu hr
    (fun h => by rw [h,zero_pow (by decide : 2 ≠ 0)] at hr; exact (node_pos i).ne hr) hv

theorem Witness.lower {d : ℕ} (h : Witness d) (hd : 1 ≤ d) :
    ↑(4*d-3) ≤ HP d := by
  obtain ⟨q,v,hq,he,hs⟩ := h
  obtain ⟨ε,h₁,h₂⟩ := ((shots_eventually he hs (σ := 1) (by norm_num)).and
    (shots_eventually he hs (σ := -1) (by norm_num))).exists
  refine le_trans ?_ (count_le_HP ((unit_degree _ _).mpr (hq ε)))
  have hc : count (unitPair (perturb q ε)) 0 = count (perturb q ε) (-1) := by
    rw [count,count,unit_isolated]
  rw [hc,count_decomposition,ite_eq_right h₁.noncenter,
    show 4*d-3 = (2*d-2)+(2*d-2)+1 by omega,Nat.cast_add,Nat.cast_add,Nat.cast_one]
  exact add_le_add (add_le_add (h₁.lower (by norm_num)) (h₂.lower (by norm_num))) le_rfl


end
end SmalePugh.Proof.Sample
end

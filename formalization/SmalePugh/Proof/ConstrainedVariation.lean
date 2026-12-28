module

public import SmalePugh.Proof.Pencils
import Mathlib.Tactic.Linarith

/-!
# Eliminating derivatives of the perturbations by a change in the variation
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Generic
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Polynomial Arc

section
variable {U V W G H H' A B D : Band}

theorem correctA (hU : Rate U (law G B U))
    (hV : Rate V (linear G B U * V + (0*U^3+D*U^2))) (hW : Rate W D) :
    Rate (V-W*U^2) (linear G B U * (V-W*U^2) + W*G*U^4) := by
  have h : Rate (U^2) (law G B U*U+U*law G B U) := by
    rw [sq]
    exact hU.mul hU
  exact (hV.sub (hW.mul h)).congr (by unfold linear law; ring)

theorem correctB (hU : Rate U (law A G U))
    (hV : Rate V (linear A G U * V + ((-W * (H' + G) - H * D)*U^3+0*U^2)))
    (hW : Rate W D) (hH : Rate H H') :
    Rate (V+H*W*U^3) (linear A G U * (V+H*W*U^3) + -(W*G*U^3*(1-H*U))) := by
  have h : Rate (U^3) (3*U^2*law A G U) := by
    rw [pow_succ,sq]
    exact ((hU.mul hU).mul hU).congr (by ring)
  exact (hV.add ((hH.mul hW).mul h)).congr (by unfold linear law; ring)

end

variable {g B P : Polynomial ℝ} {s x : ℝ}

theorem index_mem (t : Index) : (t:ℝ) ∈ Icc (0:ℝ) 1 := by
  rw [← uIcc_of_le zero_le_one]
  exact t.prop

@[simp] theorem window_zero (g : Polynomial ℝ) : lift (window g) (initial 0 1) = 0 := by
  rw [lift_eval,show ((initial 0 1):ℝ) = 0 from rfl]
  simp [window]

@[simp] theorem window_one (g : Polynomial ℝ) : lift (window g) (final 0 1) = 0 := by
  rw [lift_eval,show ((final 0 1):ℝ) = 1 from rfl]
  simp [window]

theorem window_weight (hg : ChangesSign g) :
    (∀ t, 0 ≤ (lift (window g) * lift g) t) ∧ ∃ t, 0 < (lift (window g) * lift g) t := by
  have ht (t : Index) : (lift (window g)*lift g) t =
      (t:ℝ)*(1-t)*g.eval (t:ℝ)^2 := by
    simp only [ContinuousMap.mul_apply,lift_eval,window,eval_mul,eval_sub,eval_X,eval_one]
    ring
  constructor
  · intro t
    rw [ht]
    exact mul_nonneg (mul_nonneg (index_mem t).1 (sub_nonneg.mpr (index_mem t).2)) (sq_nonneg _)
  obtain ⟨t,ht',hp⟩ := hg.1
  refine ⟨⟨t,Icc_subset_uIcc (Ioo_subset_Icc_self ht')⟩,?_⟩
  rw [ht]
  exact mul_pos (mul_pos ht'.1 (sub_pos.mpr ht'.2)) (sq_pos_of_pos hp)

theorem state_ne {A B U : Band} (h : IVP A B x U) (hx : x ≠ 0) (t : Index) : U t ≠ 0 := by
  have he := h.diff (ivp_zero _ _) t
  rw [ContinuousMap.zero_apply,sub_zero,sub_zero,← Real.exp_eq_exp_ℝ] at he
  exact he.symm ▸ mul_ne_zero hx (Real.exp_pos _).ne'

theorem preserveA_hyperbolic (hg : ChangesSign g) (h : RegularAt (preserveA g B) s)
    (hx : x ∈ closed (preserveA g B s) 0) (hn : x ≠ 0) :
    Hyperbolic (preserveA g B s) 0 x := by
  apply h x hx
  obtain ⟨U,V,hU,hV,hv,he⟩ := (preserveA_family g B).variation hx.1
    (hasDerivAt_const s (lift g)) (deriv_lift B (window g).derivative s)
  have hc := correctA hU.2 hv (lift_rate (window g))
  obtain ⟨h₀,t,ht⟩ := window_weight hg
  have hi := finish_pos (by simp [hV,-lift_eval]) hc
    (fun u => by rw [ContinuousMap.mul_apply,ContinuousMap.pow_apply]
                 exact mul_nonneg (h₀ u) ((by decide : Even 4).pow_nonneg _))
    ⟨t,by rw [ContinuousMap.mul_apply,ContinuousMap.pow_apply]
          exact mul_pos ht ((by decide : Even 4).pow_pos (state_ne hU hn t))⟩
  rw [he]
  simpa [-lift_eval] using hi.ne'

end
end SmalePugh.Proof.Generic
end

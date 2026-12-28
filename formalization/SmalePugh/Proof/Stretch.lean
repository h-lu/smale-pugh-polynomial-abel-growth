module

public import SmalePugh.Proof.CurveChart
import Mathlib.Tactic.Linarith

/-!
# Transport between the unit interval and an oriented segment
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped unitInterval
namespace SmalePugh.Proof
open Support
@[expose] public section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a b t : ℝ} {r : E} {F : ℝ → E → E} {x y : ℝ → E}

theorem follows_mono (hx : Follows F a b r x) (ht : t ∈ uIcc a b) : Follows F a t r x :=
  ⟨hx.1,hx.2.1.mono (uIcc_subset_uIcc_left ht),fun u hu =>
    (hx.2.2 u (uIcc_subset_uIcc_left ht hu)).mono (uIcc_subset_uIcc_left ht)⟩

def stretch (a b t : ℝ) := t * (b-a) + a

@[simp] theorem stretch_zero (a b : ℝ) : stretch a b 0 = a := by simp [stretch]
@[simp] theorem stretch_one (a b : ℝ) : stretch a b 1 = b := by simp [stretch]

theorem stretch_mem (a b : ℝ) : MapsTo (stretch a b) I (uIcc a b) := by
  intro t ht
  simpa only [stretch,AffineMap.lineMap_apply_module',smul_eq_mul] using
    (convex_uIcc (𝕜 := ℝ) a b).lineMap_mem left_mem_uIcc right_mem_uIcc ht

theorem stretch_deriv (a b t : ℝ) : HasDerivAt (stretch a b) (b-a) t := by
  simpa only [one_mul,stretch] using! (((hasDerivAt_id' t).mul_const (b-a)).add_const a)

def unitRHS (F : ℝ → E → E) (a b s : ℝ) (u : E) := (b-a) • F (stretch a b s) u

theorem to_unit (hx : Follows F a b r x) :
    Follows (unitRHS F a b) 0 1 r (x ∘ stretch a b) := by
  refine Curve.unit_follows_iff.mpr ⟨by simp [hx.1],fun s hs => ?_⟩
  exact (hx.2.2 _ (stretch_mem a b hs)).scomp s (stretch_deriv a b s).hasDerivWithinAt
    (stretch_mem a b)

theorem follows_point (F : ℝ → E → E) (a : ℝ) (r : E) :
    Follows F a a r (fun _ => r) := by
  unfold Follows
  rw [uIcc_self]
  refine ⟨rfl,continuousOn_const,?_⟩
  intro t ht
  change t = a at ht
  subst t
  have hd : HasDerivAt (fun s : ℝ => r + (s-a) • F a r) (F a r) a := by
    simpa using ((((hasDerivAt_id' a).sub_const a).smul_const (F a r)).const_add r)
  exact hd.hasDerivWithinAt.congr (by simp) (by simp)

theorem from_unit [CompleteSpace E] (hy : Follows (unitRHS F a b) 0 1 r y) :
    ∃ x, Follows F a b r x ∧ x b = y 1 := by
  rw [Curve.unit_follows_iff] at hy
  by_cases he : b = a
  · subst b
    have hd : ∀ t ∈ I, HasDerivWithinAt y 0 I t := by
      simpa [unitRHS] using hy.2
    have h : y 1 = y 0 := by
      have hh := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le
        (f := y) (f' := fun _ => (0:E)) (zero_le_one (α := ℝ))
        (fun s hs => (hd _ hs).continuousWithinAt)
        (fun s hs => ((hd _ (Ioo_subset_Icc_self hs)).hasDerivAt
          (Icc_mem_nhds hs.1 hs.2)).hasDerivWithinAt) intervalIntegrable_const
      simpa [sub_eq_zero] using hh.symm
    exact ⟨_,follows_point _ _ _,(h.trans hy.1).symm⟩
  let u := fun t => (t-a)/(b-a)
  have hne := sub_ne_zero.mpr he
  have hm : MapsTo u (uIcc a b) I := by
    intro t ht
    rcases lt_or_gt_of_ne he with h | h
    · rw [uIcc_of_gt h] at ht
      exact ⟨div_nonneg_of_nonpos (sub_nonpos.mpr ht.2) (sub_nonpos.mpr h.le),
        (div_le_iff_of_neg (sub_neg.mpr h)).mpr (by rw [one_mul]; gcongr; exact ht.1)⟩
    · rw [uIcc_of_lt h] at ht
      exact ⟨div_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr h.le),
        (div_le_iff₀ (sub_pos.mpr h)).mpr (by rw [one_mul]; gcongr; exact ht.2)⟩
  have hd (t) (ht : t ∈ uIcc a b) :
      HasDerivWithinAt (y ∘ u) (F t (y (u t))) (uIcc a b) t := by
    have hu : HasDerivAt u (1/(b-a)) t := ((hasDerivAt_id' t).sub_const a).div_const _
    have h := (hy.2 _ (hm ht)).scomp t hu.hasDerivWithinAt hm
    rw [unitRHS,show stretch a b (u t) = t by simp [stretch,u,hne],smul_smul,
      one_div,inv_mul_cancel₀ hne,one_smul] at h
    exact h
  exact ⟨_,⟨by simp [u,hy.1],fun t ht => (hd t ht).continuousWithinAt,hd⟩,
    by simp [u,hne]⟩

end
end SmalePugh.Proof
end

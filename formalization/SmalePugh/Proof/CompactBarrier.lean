module

public import SmalePugh.Proof.SystemRows
public import SmalePugh.Proof.TrialBounds
import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Positivity

/-!
# A weighted comparison principle for the singular differential system
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.PF
open SmalePugh.Support
@[expose] public section

open Bern


abbrev tol : ℝ := 1/1000000000

def envelope (c x : ℝ) := tol*x^4+c*Real.exp (100*x)

theorem envelope_deriv (c x : ℝ) :
    HasDerivAt (envelope c) (4*tol*x^3+100*c*Real.exp (100*x)) x := by
  convert (((hasDerivAt_id' x).fun_pow 4).const_mul tol).add
    ((((hasDerivAt_id' x).const_mul 100).exp).const_mul c) using 1
  · rfl
  norm_num; ring

theorem touch_slope {f g : ℝ → ℝ} {x a b : ℝ} (hx : 0 < x) (hf : HasDerivAt f a x)
    (hg : HasDerivAt g b x) (he : f x = g x) (ht : ∀ y ∈ Icc 0 x, f y ≤ g y) :
    b ≤ a := by
  apply sub_nonneg.mp
  apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp (hf.sub hg)).1
  filter_upwards [Ico_mem_nhdsLT hx] with y hy
  rw [slope_def_field,Pi.sub_apply,Pi.sub_apply,he,sub_self,sub_zero]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (ht y ⟨hy.1,hy.2.le⟩)) (sub_nonpos.mpr hy.2.le)

theorem touch {E : ℝ → Vec} {t : ℝ} {k : Idx} (ht : 0 ≤ t)
    (hcont : ∀ i, ContinuousOn (fun y => E y i) (Icc 0 t)) (h₀ : ∀ i, E 0 i = 0)
    (htop : tol*t^4 < |E t k|) :
    ∃ x ∈ Ioc 0 t, ∃ i : Idx, ∃ c : ℝ, 0 < c ∧ |E x i| = envelope c x ∧
      ∀ y ∈ Icc 0 x, ∀ j, |E y j| ≤ envelope c y := by
  let F (i : Idx) (y : ℝ) := (|E y i|-tol*y^4)/Real.exp (100*y)
  have hc (i : Idx) : ContinuousOn (F i) (Icc 0 t) :=
    ((hcont i).abs.sub (continuous_const.mul (continuous_id'.pow 4)).continuousOn).div
      (continuous_const.mul continuous_id').rexp.continuousOn (fun _ _ => (Real.exp_pos _).ne')
  choose u hu hm using fun i =>
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht) (hc i)
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image (fun i => F i (u i)) Finset.univ_nonempty
  have h (j : Idx) (y : ℝ) (hy : y ∈ Icc 0 t) : F j y ≤ F i (u i) :=
    ((hm j) hy).trans (hi j (Finset.mem_univ j))
  have hp : 0 < F i (u i) :=
    lt_of_lt_of_le (div_pos (sub_pos.mpr htop) (Real.exp_pos _)) (h k t (right_mem_Icc.mpr ht))
  have hz : 0 < u i := (hu i).1.lt_of_ne (by
    intro he; rw [← he] at hp; simp [F,h₀] at hp)
  refine ⟨u i,⟨hz,(hu i).2⟩,i,F i (u i),hp,?_,?_⟩
  · unfold envelope F; rw [div_mul_cancel₀ _ (Real.exp_pos _).ne']; ring
  intro y hy j
  have he := (div_le_iff₀ (Real.exp_pos (100*y))).mp
    (h j y ⟨hy.1,hy.2.trans (hu i).2⟩)
  unfold envelope; linarith

theorem envelope_dot {x c : ℝ} (hx : x ∈ Ico (0:ℝ) 1) (hc : 0 ≤ c)
    {v : Vec} {i : Idx} (hv : ∀ j, |v j| ≤ envelope c x) (he : v i = envelope c x) :
    dot (A x i) v ≤ p x*(tol*x^4) + 100*x*p x*(c*Real.exp (100*x)) := by
  have hp := p_lower hx
  rcases le_total (100*x*p x) (p x) with h|h
  · refine (signed_dot hx _ hv he).trans ?_
    rw [envelope,mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right h (by unfold tol; positivity)) le_rfl
  refine (le_abs_self _).trans ((dot_bound (row_le hx i) hv).trans ?_)
  rw [envelope,mul_add]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right h (by positivity))

end
end SmalePugh.Proof.PF
end

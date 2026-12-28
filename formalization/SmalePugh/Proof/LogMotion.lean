module

public import SmalePugh.Proof.ProfileHomogeneous
import Mathlib.Tactic.Linarith

/-!
# Global existence on the positive half-line by comparison in logarithmic coordinates
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Kinetics
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Real Polynomial Scalar

theorem decreasing_solution {a b : ℝ} (hab : a ≤ b) (r : ℝ) {F : RHS}
    (hf : ∀ t ∈ Icc a b, ∀ y : ℝ, ContDiffAt ℝ 1 (Function.uncurry F) (t,y))
    (hp : ∀ t ∈ Ioo a b, ∀ y : ℝ, 0 ≤ F t y)
    (hm : ∀ t ∈ Ioo a b, Antitone (F t)) :
    ∃ x, Follows F a b r x ∧ ∀ t ∈ Icc a b, r ≤ x t := by
  have hc : ContinuousOn (fun t => F t r) (Icc a b) := fun t ht =>
    ((hf t ht r).continuousAt.comp (f := fun t : ℝ => (t,r)) (continuousAt_id.prodMk_nhds continuousAt_const)).continuousWithinAt
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have h₀ : 0 ≤ M := (norm_nonneg _).trans (hM a (left_mem_Icc.mpr hab))
  let R := M*(b-a)/2
  let u : ℝ → ℝ := fun _ => r+R
  have hR : 0 ≤ R := div_nonneg (mul_nonneg h₀ (sub_nonneg.mpr hab)) (by norm_num)
  have hs := isCompact_Icc.prod (isCompact_closedBall (r+R) R) (s := Icc a b)
  have hk := regular_c1 (F := F) hs (fun p h => hf _ h.1 _)
  obtain ⟨K,hg⟩ := hk.clamp hs (x := u) (a := a) (b := b) continuousOn_const hR
    (fun _ ht _ hv => ⟨ht,hv⟩)
  obtain ⟨x,hx⟩ := hg.solution hab r
  let V (t : ℝ) := clamped u R F t (x t)
  obtain ⟨h₁,h₂⟩ := on_segment hab hx
  have hv (t : ℝ) (ht : t ∈ interior (Icc a b)) :
      HasDerivWithinAt x (V t) (interior (Icc a b)) t :=
    (h₂ _ (interior_subset ht)).mono interior_subset
  have hub (t : ℝ) (ht : t ∈ interior (Icc a b)) : V t ≤ M := by
    have h₃ := clip_mem hR u t (x t)
    rw [Real.closedBall_eq_Icc] at h₃
    have h₄ : r ≤ clip u R t (x t) := (show r ≤ u t-R by unfold u; linarith).trans h₃.1
    exact (hm t (by rwa [interior_Icc] at ht) h₄).trans
      ((le_abs_self _).trans (hM t (interior_subset ht)))
  have hlo := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) h₁ hv
    (fun t ht => hp t (by rwa [interior_Icc] at ht) _)
  have hhi : MonotoneOn (fun t => M*t-x t) (Icc a b) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
    (((continuousOn_const (c := M)).mul continuousOn_id).sub h₁)
    (f' := fun t => M*1 - V t)
    (fun t ht => ((hasDerivAt_id' t).hasDerivWithinAt.const_mul M).sub (hv t ht))
    (fun t ht => by simpa using sub_nonneg.mpr (hub t ht))
  have hl (t : ℝ) (ht : t ∈ Icc a b) : r ≤ x t :=
    hx.1.symm.le.trans (hlo (left_mem_Icc.mpr hab) ht ht.1)
  refine ⟨x,⟨hx.1,hx.2.1,fun t ht => ?_⟩,hl⟩
  have ht' := (uIcc_of_le hab) ▸ ht
  have hu : M*a-x a ≤ M*t-x t := hhi (left_mem_Icc.mpr hab) ht' ht'.1
  have hd : dist (x t) (u t) ≤ R := by
    rw [dist_eq,abs_le]
    unfold u R
    constructor <;> nlinarith [hl t ht',hx.1,mul_le_mul_of_nonneg_left ht'.2 h₀]
  rw [← clamp_eq (x := u) (F := F) hd]
  exact hx.2.2 _ ht

def logField (first : Bool) (c : ℝ) (Q : Polynomial ℝ) (t y : ℝ) :=
  c * compactRHS first Q.natDegree (homo Q) t (exp y) / exp y

variable {c z t : ℝ} {Q : Polynomial ℝ} {first : Bool}

theorem log_field_eq (hp : Profile Q) (ht : t ∈ Ioo (-1:ℝ) 1) (first : Bool) (c y : ℝ) :
    logField first c Q t y = c*jac t*quotient first (exp y) (Q.eval (line t)) := by
  rw [logField,compactRHS_eq (Q := Q.eval) (profile_degree hp) ht (homo_eq Q ht) (exp_pos _),quotient]
  ring

theorem smooth_log (first : Bool) (c : ℝ) (hp : Profile Q)
    (ht : t ∈ Icc (-1:ℝ) 1) (y : ℝ) :
    ContDiffAt ℝ 1 (Function.uncurry (logField first c Q)) (t,y) := by
  obtain ⟨hh,he⟩ := homo_sign hp ht
  have hd : ContDiffAt ℝ 1 (fun s : ℝ × ℝ => den s.1^Q.natDegree) (t,y) :=
    by unfold den; fun_prop
  have hf : ContDiffAt ℝ 1 (fun s : ℝ × ℝ => homo Q s.1) (t,y) :=
    by unfold homo den; fun_prop
  have hg : ContDiffAt ℝ 1 (fun s : ℝ × ℝ => density Q.natDegree s.1) (t,y) :=
    by unfold density den; fun_prop
  have hk := core_smooth first hd hf contDiffAt_snd.exp
    (pow_nonneg (den_nonneg ht) _) hh he (exp_pos _)
  exact (contDiffAt_const.mul (hg.mul hk)).div contDiffAt_snd.exp (exp_pos _).ne'

end
end SmalePugh.Proof.Kinetics
end

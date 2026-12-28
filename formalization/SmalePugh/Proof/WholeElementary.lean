module

public import SmalePugh.Proof.LogMotion
import Mathlib.Tactic.Linarith

/-!
# Solutions with prescribed incoming limit for every admissible letter
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Kinetics
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Real Polynomial

variable {first : Bool} {c z : ℝ} {Q : Polynomial ℝ} {a : Letter}

theorem compact_exists (first : Bool) (hc : 0 < c) (hp : Profile Q) (hz : 0 < z) :
    ∃ y, ClosedMotion first c Q.eval z y := by
  have hs (t : ℝ) (ht : t ∈ Ioo (-1:ℝ) 1) (y : ℝ) :
      0 ≤ logField first c Q t y := by
    rw [log_field_eq hp ht]
    exact (mul_pos (mul_pos hc (jac_pos ht)) (quo_pos _ (exp_pos _) (hp.2.2 _))).le
  have hm (t : ℝ) (ht : t ∈ Ioo (-1:ℝ) 1) : Antitone (logField first c Q t) := by
    intro x y hxy
    rw [log_field_eq hp ht,log_field_eq hp ht]
    exact mul_le_mul_of_nonneg_left (quo_anti _ (exp_pos _) (exp_le_exp.mpr hxy)
      (hp.2.2 _)) (mul_pos hc (jac_pos ht)).le
  have hh : (-1:ℝ) ≤ 1 := by norm_num
  obtain ⟨x,hx,_⟩ := decreasing_solution hh (log z)
    (fun _ ht => smooth_log first c hp ht) hs hm
  obtain ⟨h₁,h₂⟩ := Scalar.on_segment hh hx
  refine ⟨exp (x 1),exp ∘ x,by rw [Function.comp_apply,hx.1,exp_log hz],rfl,
    continuous_exp.comp_continuousOn h₁,fun t ht => ⟨exp_pos _,?_⟩⟩
  have hd := ((h₂ t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).exp
  rw [logField,compactRHS_eq (Q := Q.eval) (profile_degree hp) ht (homo_eq Q ht) (exp_pos _),
    mul_div_cancel₀ _ (exp_pos _).ne'] at hd
  exact hd

theorem step_path (first : Bool) (ha : 0 < a.1) (hp : Profile a.2) (hz : 0 < z) :
    Elementary first a z (step first a z) := by
  obtain ⟨y,h⟩ := compact_exists first ha hp hz
  have he : Elementary first a z y := h.elementary
  rw [step_eq ha hp hz he]
  exact he

theorem step_strict (first : Bool) (ha : 0 < a.1) (hp : Profile a.2) (hz : 0 < z) :
    z < step first a z := by
  obtain ⟨X,hX,hx,h⟩ := step_path first ha hp hz
  have hm : StrictMono X :=
    strictMono_of_deriv_pos (fun v => by
      rw [(h v).2.deriv]
      exact mul_pos ha (kernel_pos _ (h v).1 (hp.2.2 _)))
  exact (hm.monotone.le_of_tendsto hX 0).trans_lt
    ((hm (show (0:ℝ)<1 by norm_num)).trans_le (hm.monotone.ge_of_tendsto hx 1))

theorem run_le {m : ℕ} {w : Word} (hw : Admissible m w) (hz : 0 < z) :
    z ≤ run first w z := by
  induction w generalizing z with
  | nil => exact le_rfl
  | cons a w ih =>
    obtain ⟨ha,hp,_⟩ := hw a (by simp)
    have hl := step_strict first ha hp hz
    exact hl.le.trans (ih (fun b hb => hw b (List.mem_cons_of_mem _ hb)) (hz.trans hl))

theorem elementary_log (first : Bool) (ha : 0 < a.1) (hp : Profile a.2) (hz : 0 < z) :
    ∃ X : ℝ → ℝ, Tendsto X atBot (𝓝 (log z)) ∧ Tendsto X atTop (𝓝 (log (step first a z))) ∧
    ∀ v, HasDerivAt X (a.1 * quotient first (exp (X v)) (a.2.eval v)) v := by
  obtain ⟨Y,hY,hy,h⟩ := step_path first ha hp hz
  refine ⟨log ∘ Y,hY.log hz.ne',hy.log (hz.trans (step_strict first ha hp hz)).ne',fun v => ?_⟩
  rw [Function.comp_apply,exp_log (h v).1,quotient,← mul_div_assoc]
  exact (h v).2.log (h v).1.ne'

end
end SmalePugh.Proof.Kinetics
end

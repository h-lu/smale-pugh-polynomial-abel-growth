module

public import SmalePugh.Proof.Responses
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# A full passage around each active bracket in either orientation
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Compress
open Support Support.Flow Support.Lens Support.Compression Support.Planar
@[expose] public section

variable {p : Pair} {m n : ℕ} {σ τ : ℝ} {T : ℝ → ℝ} {I : ℝ × ℝ}

theorem factored_order (h : Factored p τ σ I T) :
    StrictMonoOn T (Icc I.1 I.2) := by
  obtain ⟨_,_,b,hb,hu⟩ := h
  intro a ha v hv hav
  obtain ⟨x,hx,he,hs⟩ := hu a ha
  obtain ⟨y,hy,he',hs'⟩ := hu v hv
  rw [← he,← he']
  let U := {z : Plane | 0 < σ*(z.2-q p z.1)}
  apply Scalar.ordered_paths (U := U) _ zero_le_one hx hy (fun t ht => hb.trans_le (hs t ht))
    (fun t ht => hb.trans_le (hs' t ht)) hav
  intro C hc hi
  refine Scalar.regular_c1 hc ?_
  intro z hz
  have hn : z.2-q p z.1 ≠ 0 := right_ne_zero_of_mul (show 0 < σ*(z.2-q p z.1) from hi hz).ne'
  have hp : ContDiff ℝ 1 (fun t => p.1.eval t) :=
    contDiff_iff_contDiffAt.mpr fun t => (analytic_poly p.1 t).contDiffAt
  unfold Function.uncurry active
  fun_prop (disch := exact hn)

theorem factored_positive (h : Factored p τ σ I T) :
    ∀ a ∈ Icc I.1 I.2, 0 < σ*T a := by
  obtain ⟨_,_,b,hb,hu⟩ := h
  intro a ha
  obtain ⟨x,_,he,hs⟩ := hu a ha
  simpa only [q_one,sub_zero,he] using hb.trans_le (hs 1 (right_mem_Icc.mpr zero_le_one))

theorem factor_pos (σ τ : ℝ) : 0 < factor σ τ := Real.exp_pos _

theorem factored_cont (h : Factored p τ σ I T) :
    ContinuousOn (fun a => factor σ τ*T a) (Icc I.1 I.2) := by
  simpa only [id_eq,sub_add_cancel] using h.2.1.2.1.fun_add continuousOn_id

namespace Family
variable (P : Family m n p)

theorem active_response (h : Factored p τ σ I T) :
    P.Response τ σ (Icc I.1 I.2) false false true false T := by
  obtain ⟨b,L,hb,_,hs⟩ := factored_bound h
  intro ε hε
  have hd := half_pos hε
  filter_upwards [P.both τ h.1 (isCompact_Icc (a := I.1) (b := I.2)) hb L hd,
    (limit_δ (tendsto_id (x := stages))).eventually (active_time p hb hd)]
    with w hw ht f g hf a ha
  obtain ⟨y,hy,he,hm⟩ := hs a ha
  obtain ⟨u,hu,hv⟩ := active_piece ((hw _ _ hf _ ha).2 y hy hm)
  have hh := ht σ h.1 a y hy (fun t h => (hm t h).2) 1
  rw [time_end,ideal] at hh
  simp only [Bool.false_eq_true,ite_false,phase_one,he] at hh
  rw [abs_sub_comm] at hh
  exact ⟨u,hu,(abs_sub_le _ _ _).trans_lt ((add_lt_add hv hh).trans_eq
    (add_halves _))⟩

theorem full_response (hm : 1 ≤ m) (hmn : m ≤ n) (h : Factored p τ σ I T) :
    P.Response τ σ (Icc I.1 I.2) false false false false (fun a => factor σ τ*T a) := by
  have hT := factored_cont h
  have hp := factor_pos σ τ
  have hT' : ContinuousOn T (Icc I.1 I.2) := by
    simpa only [mul_div_cancel_left₀ _ hp.ne'] using hT.div_const (factor σ τ)
  have hs (a) (ha : a ∈ Icc I.1 I.2) : 0 < σ*(factor σ τ*T a) := by
    rw [mul_left_comm]
    exact mul_pos hp (factored_positive h a ha)
  have h₁ := Response.extend P h.1 isCompact_Icc hT' (factored_positive h) hp
    (Or.inl rfl) (P.active_response h) (P.turn_step hm hmn τ h.1 true)
  have h₂ := Response.extend P h.1 isCompact_Icc hT hs one_pos (Or.inr rfl) h₁ (P.outer_step τ h.1)
  simp only [one_mul] at h₂
  have h₃ := Response.extend P h.1 isCompact_Icc hT hs one_pos (Or.inr rfl) h₂
    (P.turn_step hm hmn τ h.1 false)
  simpa only [one_mul] using h₃

end Family

end
end SmalePugh.Proof.Compress
end

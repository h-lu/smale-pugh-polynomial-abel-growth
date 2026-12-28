module

public import SmalePugh.Proof.OrientedTime
import Mathlib.Tactic.Linarith

/-!
# Limit of an oriented passage for either positive kernel
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Kinetics
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Real Scalar Polynomial

variable {ι : Type} {l : Filter ι} {δ : ι → ℝ} {A H : ι → ℝ → ℝ}
  {a b c e d z : ℝ} {Q : Polynomial ℝ} {first : Bool}

theorem ideal_oriented (first : Bool) (δ : ι → ℝ) (c : ℝ) (hd : d ≠ 0)
    (Q : Polynomial ℝ) (i : ι) :
    oriented d (ideal first δ c d Q i) = rate first (fun _ => 1/δ i)
      (narrow δ (d*c) Q i) := by
  ext t x
  rw [oriented,ideal,fieldAt,rate,rate,fast,narrow,narrow,eval_tilt,zoom,zoom,
    ← mul_div_assoc,mul_sub,mul_div_cancel₀ _ hd]
  field_simp

theorem ideal_trace (first : Bool) (h : Passage l δ A H a b c e d Q) (hz : 0 < z) :
    ∃ Y : ι → ℝ → ℝ, (∀ᶠ i in l,
      Trace (oriented d (ideal first δ c d Q i)) (d*a) (d*b) (Y i) ∧
        ∀ t ∈ Icc (d*a) (d*b), Y i t ∈ Icc (log z) (log (step first (1,Q) z)) ∧
          Antitone (oriented d (ideal first δ c d Q i) t)) ∧
      Tendsto (fun i => Y i (d*a)) l (𝓝 (log z)) ∧
      Tendsto (fun i => Y i (d*b)) l (𝓝 (log (step first (1,Q) z))) := by
  obtain ⟨Y,hY,hY',he⟩ := log_track first one_pos h.profile hz
  have hd := right_ne_zero_of_mul h.direction.ne'
  have hi := tendsto_inv_nhdsGT_zero.comp h.shrinks
  refine ⟨fun i => Y ∘ zoom (d*c) (δ i),?_,hY.comp ?_,hY'.comp ?_⟩
  · filter_upwards [h.shrinks.eventually self_mem_nhdsWithin] with i hu
    have hu' : 0 < δ i := hu
    rw [ideal_oriented first δ c hd]
    refine ⟨trace_of_global ?_ _ _,fun t _ => ⟨(he _).1,rate_anti first (by positivity)
      (h.profile.2.2 _)⟩⟩
    intro t
    have ht : HasDerivAt (zoom (d*c) (δ i)) (1/δ i) t :=
      ((hasDerivAt_id' t).sub_const _).div_const _
    convert (he (zoom (d*c) (δ i) t)).2.comp t ht using 1
    simp only [rate,one_mul,narrow,Function.comp_apply]
    exact mul_comm _ _
  · simpa only [Function.comp_apply,zoom,div_eq_mul_inv,mul_sub] using!
      hi.const_mul_atTop_of_neg h.left
  · simpa only [Function.comp_apply,zoom,div_eq_mul_inv,mul_sub] using!
      hi.const_mul_atTop h.right

theorem Passage.log_limit (h : Passage l δ A H a b c e d Q) (first : Bool) (hz : 0 < z) :
    ∃ X : ι → ℝ → ℝ, (∀ᶠ i in l, Follows (fieldAt first A H i) a b (log z) (X i)) ∧
      Tendsto (fun i => X i b) l (𝓝 (log (step first (1,Q) z))) := by
  obtain ⟨Y,hy,ha,hb⟩ := ideal_trace first h hz
  have hd := right_ne_zero_of_mul h.direction.ne'
  have hab : d*a ≤ d*b := by linarith [h.direction]
  let U := fun i => oriented d (fieldAt first A H i)
  have hu : ∀ᶠ i in l, RegularOn (U i) (Icc (d*a) (d*b) ×ˢ
      Icc (log z-1) (log (step first (1,Q) z)+1)) :=
    h.continuous.mono fun _ hi => orient_rate first hd hab hi.1 hi.2.1 hi.2.2 _ _
  obtain ⟨X,hx,hb'⟩ := tracked_existence hab hu hy (orient_defect hd (h.thin first _ _)) ha hb
  exact ⟨fun i t => X i (d*t),hx.mono fun _ hi => orient_back hd hi,hb'⟩

def kernelField (first : Bool) (A H : ℝ → ℝ) (t z : ℝ) := A t * kernel first z (H t)

theorem Passage.limit (h : Passage l δ A H a b c e d Q) (first : Bool) (hz : 0 < z) :
    ∃ Z : ι → ℝ → ℝ, (∀ᶠ i in l, Follows (kernelField first (A i) (H i)) a b z (Z i) ∧
      ∀ t, 0 < Z i t) ∧ Tendsto (fun i => Z i b) l (𝓝 (step first (1,Q) z)) := by
  obtain ⟨X,hx,he⟩ := h.log_limit first hz
  have hp : 0 < step first (1,Q) z := hz.trans (step_strict (a := (1,Q)) first one_pos h.profile hz)
  refine ⟨fun i t => exp (X i t),?_,by simpa only [exp_log hp] using he.rexp⟩
  filter_upwards [hx] with i hi
  refine ⟨⟨by simp only [hi.1,exp_log hz],hi.2.1.rexp,fun t ht => ?_⟩,fun t => exp_pos _⟩
  convert (hi.2.2 t ht).exp using 1
  unfold fieldAt rate quotient kernelField
  field_simp

end
end SmalePugh.Proof.Kinetics
end

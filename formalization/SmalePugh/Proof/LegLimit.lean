module

public import SmalePugh.Proof.LegTime
public import Mathlib.Order.Filter.Curry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Uniform control of the singular velocity after the time change
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Compress
open Support Support.Lens Support.Compression
@[expose] public section

def kick (o : Bool) (δ s : ℝ) := δ*rate o δ s/k (time o δ s)

variable {δ s : ℝ}

theorem kick_bound (h : Small δ) (o : Bool) (s : ℝ) :
    |kick o δ s| ≤ 4*|k s|/norm4 s := by
  let x := span δ*(k s^2/norm4 s)
  have hp := norm4_pos s
  have hδ := h.1
  have hx : 0 ≤ x := mul_nonneg h.span_pos.le (div_nonneg (sq_nonneg _) hp.le)
  have hk := Lens.k_pos (time_inside h o s)
  have hL : δ*x ≤ k (time o δ s) := by
    rw [k_time,show k s^4 = (k s ^ 2)^2 by ring,← div_pow,← mul_pow]
    change δ*x ≤ δ^2*(1-δ^2)+x^2
    have he : 0 ≤ δ^2*((1-δ^2)-1/2) :=
      mul_nonneg (sq_nonneg _) (by nlinarith [h.2])
    nlinarith [sq_nonneg (δ-x),sq_nonneg x]
  have hu : |turnSign o| = 1 := by cases o <;> simp [turnSign]
  have he : |δ*rate o δ s| = δ*x * (4*|k s|/norm4 s) := by
    rw [rate,phaseD]
    simp only [abs_mul,abs_div,abs_pow,abs_of_pos hp,abs_of_pos hδ,hu,one_mul,
      abs_of_pos h.span_pos,abs_of_pos (show (0:ℝ) < 4 by norm_num)]
    unfold x
    rw [← sq_abs (k s)]
    ring
  rw [kick,abs_div,abs_of_pos hk,he,div_le_iff₀ hk]
  rw [mul_comm _ (k (time _ _ _))]
  exact mul_le_mul_of_nonneg_right hL (by positivity)

variable {ι : Type} {l : Filter ι} {D S : ι → ℝ}

theorem time_limit (o : Bool) (hd : Tendsto D l (𝓝 0)) (hs : Tendsto S l (𝓝 s)) :
    Tendsto (fun i => time o (D i) (S i)) l (𝓝 (ideal o s)) := by
  have ht := (tendsto_const_nhds (x := (1:ℝ))).sub ((hd.pow 2).const_mul 2)
  simpa only [time,span,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero,one_mul,zero_add]
    using! (hd.pow 2).add (ht.mul (((ideal_cont o).tendsto s).comp hs))

theorem rate_limit (o : Bool) (hd : Tendsto D l (𝓝 0)) (hs : Tendsto S l (𝓝 s)) :
    Tendsto (fun i => rate o (D i) (S i)) l (𝓝 (turnSign o*phaseD s)) := by
  have ht := (tendsto_const_nhds (x := (1:ℝ))).sub ((hd.pow 2).const_mul 2)
  simpa only [rate,span,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero,one_mul]
    using! ht.mul (((phaseD_cont.tendsto s).comp hs).const_mul (turnSign o))

theorem kick_limit (o : Bool) (hd : Tendsto D l (𝓝[>] 0)) (hs : Tendsto S l (𝓝 s)) :
    Tendsto (fun i => kick o (D i) (S i)) l (𝓝 0) := by
  have hd' := hd.mono_right nhdsWithin_le_nhds
  by_cases h : k s = 0
  · have hc : ContinuousAt (fun z => 4*|k z|/norm4 z) s :=
      (continuousAt_const.mul Lens.k_cont.continuousAt.abs).div
        (show ContinuousAt norm4 s by unfold norm4; fun_prop) (norm4_pos s).ne'
    have ht := hc.tendsto.comp hs
    simp only [h,abs_zero,mul_zero,zero_div,Function.comp_def] at ht
    apply squeeze_zero_norm' _ ht
    filter_upwards [hd.eventually small_event] with i hi
    exact kick_bound hi o _
  have hn : k (ideal o s) ≠ 0 := by
    have he : k (ideal o s) = k s^4/norm4 s^2 := by
      simpa only [time,span,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul,sub_zero,
        zero_add,one_mul,one_pow] using k_time o 0 s
    rw [he]
    exact div_ne_zero (pow_ne_zero _ h) (pow_ne_zero _ (norm4_pos _).ne')
  simpa only [zero_mul,zero_div] using!
    (hd'.mul (rate_limit o hd' hs)).div ((Lens.k_cont.tendsto _).comp (time_limit o hd' hs)) hn

end
end SmalePugh.Proof.Compress
end

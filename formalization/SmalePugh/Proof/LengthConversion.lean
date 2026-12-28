module

public import SmalePugh.Proof.GaussianRoots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Turning the uniform logarithmic cost into the strict growth threshold
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Fusion
open SmalePugh.Support.Growth
@[expose] public section


open Real

theorem loglog_top : Tendsto (fun d : ℕ => log d) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem radical_top : Tendsto (fun d : ℕ => √(log (log d))) atTop atTop :=
  tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp loglog_top)

theorem size_tends {a : ℝ} (ha : 0 < a) : Tendsto (size a) atTop atTop :=
  tendsto_nat_floor_atTop.comp ((loglog_top.const_mul_atTop ha).atTop_mul_atTop₀ radical_top)

theorem short_cost {a : ℝ} (ha : 0 < a) :
    ∀ᶠ d : ℕ in atTop, cost (size a d) ≤ a * log d := by
  filter_upwards [loglog_top.eventually (eventually_gt_atTop 1),
    (radical_top.const_mul_atTop ha).eventually (eventually_ge_atTop 2)] with d hd he
  have h : log d ≤ (size a d : ℝ) := by
    have hh := Nat.lt_floor_add_one (a * log d * √(log (log d)))
    unfold size
    nlinarith
  have hp := log_pos (hd.trans_le h)
  have hq := log_le_log (show 0 < log d by linarith) h
  rw [cost, div_le_iff₀ (sqrt_pos_of_pos hp)]
  have h0 : 0 < log d := by linarith
  apply (Nat.floor_le (show 0 ≤ a * log d * √(log (log d)) by positivity)).trans
  gcongr

theorem gain_samples {a c : ℝ} (ha : 0 < a) (hc : c < a * log 2) :
    ∀ᶠ d : ℕ in atTop, growth c d < ↑(2^(size a d)-1 : ℕ) := by
  have ht := ((loglog_top.atTop_mul_atTop₀ radical_top).const_mul_atTop (sub_pos.mpr hc))
  filter_upwards [ht.eventually (eventually_gt_atTop (2*log 2)),
    eventually_gt_atTop 0, (size_tends ha).eventually (eventually_ge_atTop 1)] with d hd hd0 hn
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd0
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hf : a * log d * √(log (log d)) < (size a d : ℝ)+1 := Nat.lt_floor_add_one _
  have hlt : log d * (c * √(log (log d))) + log 2 < size a d * log 2 := by
    linarith [mul_lt_mul_of_pos_right hf h2]
  have hl := exp_lt_exp.mpr hlt
  rw [exp_add, exp_nat_mul, exp_log (by norm_num : (0:ℝ) < 2)] at hl
  have hk : 2 ≤ 2^size a d := by
    simpa only [pow_one] using (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
  have hk' : (2:ℝ) ≤ 2^size a d := by exact_mod_cast hk
  rw [growth, ENat.natCast_lt_natCast, Nat.floor_lt (by positivity), Nat.cast_sub (by omega), Nat.cast_one,
    Nat.cast_pow, Nat.cast_ofNat, rpow_def_of_pos hd']
  linarith

theorem degree_conversion : DegreeConversion := by
  intro C hC
  let a := (2*C)⁻¹
  have ha : 0 < a := by unfold a; positivity
  refine ⟨a,ha,?_⟩
  intro c _ hc M hM n
  filter_upwards [(size_tends ha).eventually (eventually_ge_atTop n),
    short_cost ha, gain_samples ha hc, loglog_top.eventually (eventually_ge_atTop (2*log M)),
    eventually_gt_atTop 0] with d hd he hu hm hd0
  refine ⟨hd, ?_, hu⟩
  rw [← log_le_log_iff (by positivity) (by positivity), log_mul hM.ne' (exp_pos _).ne', log_exp]
  have hx := mul_le_mul_of_nonneg_left he hC.le
  rw [← mul_assoc, show C*a = 1/2 by unfold a; field_simp] at hx
  linarith

end
end SmalePugh.Proof.Fusion
end

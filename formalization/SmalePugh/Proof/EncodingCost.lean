module

public import SmalePugh.Proof.EncodingLength
public import SmalePugh.Proof.ShortFormula
public import SmalePugh.Proof.LengthConversion
import Mathlib.Tactic.Linarith

/-!
# The simultaneous logarithmic cost of length and profile degree
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Fusion
open SmalePugh.Support.Growth
@[expose] public section


open Real

theorem root_scale {x : ℝ} (hx : 1 ≤ x) {r h : ℝ} (hr : r ≤ x^2) (hh : h ≤ 2*x^4)
    (_hr' : 0 ≤ r) (hh' : 1 ≤ h) :
    (56*r*h+4*h*log (2*h)) * √(log (x^8)) ≤ 528*x^8 := by
  have hx' : 0 < x := by linarith
  have hlg : log (2*h) ≤ 8*x := by
    have he : 2*h ≤ 4*x^4 := by linarith
    have hk := log_le_log (show 0 < 2*h by linarith) he
    rw [log_mul (by norm_num : (4:ℝ) ≠ 0) (by positivity),log_pow] at hk
    push_cast at hk
    linarith [log_le_sub_one_of_pos hx',log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  have h₀ := log_nonneg (show 1 ≤ 2*h by linarith)
  have hlg' : √(log (x^8)) ≤ 3*x := by
    rw [log_pow,sqrt_le_iff]
    push_cast
    exact ⟨by positivity,by nlinarith [log_le_sub_one_of_pos hx']⟩
  calc
    _ ≤ (56*x^2*(2*x^4)+4*(2*x^4)*(8*x))*(3*x) := by gcongr
    _ = 336*x^7 + 192*x^6 := by ring
    _ ≤ 336*x^8 + 192*x^8 := by gcongr <;> norm_num
    _ = _ := by ring

theorem word_total {s : Shape} (hs : WellFormed s) {n : ℕ} (hn : 1 < n) (hr : R s ^ 4 ≤ n) :
    let h := ⌈√(n:ℝ)⌉₊
    log (wordLength (spanLength h) (R s) (S s)) + log (cap h) ≤ log (S s) + 528*cost n := by
  let h := ⌈√(n:ℝ)⌉₊
  have hh : 0 < h := (ceil_radical (by omega : 0 < n)).1
  have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
  let x := √√√(n:ℝ)
  have hx : x^2 = √√(n:ℝ) := sq_sqrt (by positivity)
  have hx₄ : x^4 = √(n:ℝ) := by rw [show x^4 = (x^2)^2 by ring,hx,sq_sqrt (by positivity)]
  have hx₈ : x^8 = (n:ℝ) := by rw [show x^8 = (x^4)^2 by ring,hx₄,sq_sqrt (by positivity)]
  have hx' : 1 ≤ x := by
    unfold x
    exact one_le_sqrt.mpr (one_le_sqrt.mpr (one_le_sqrt.mpr hn'.le))
  have h₁ : (R s:ℝ) ≤ x^2 := by
    rw [hx,le_sqrt (by positivity) (by positivity),le_sqrt (by positivity) (by positivity),
      ← pow_mul]
    exact_mod_cast hr
  have h₂ : (h:ℝ) ≤ 2*x^4 := by
    rw [hx₄]
    linarith [show (h:ℝ) < √(n:ℝ)+1 from Nat.ceil_lt_add_one (by positivity),one_le_sqrt.mpr hn'.le]
  have he := root_scale hx' h₁ h₂ (by positivity) (by exact_mod_cast hh)
  rw [hx₈] at he
  have he' : 56 * (R s:ℝ) * h + 4*h*log (2*h) ≤ 528*cost n := by
    rw [cost,← mul_div_assoc,le_div_iff₀ (sqrt_pos_of_pos (log_pos hn'))]
    exact he
  exact (add_le_add (word_bound hs hh) (log_cap hh)).trans (by linarith)

end
end SmalePugh.Proof.Fusion
end

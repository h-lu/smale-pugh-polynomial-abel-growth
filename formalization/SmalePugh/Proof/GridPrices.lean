module

public import SmalePugh.Proof.BlockSizes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# A uniform telescoping bound for the accumulated formula widths
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Fusion
open SmalePugh.Support.Growth
@[expose] public section


open Real

/-- There are l mergers before the two remaining vertices are contracted. -/
def width (l : ℕ) := 2^(2^l)

theorem width_step (l : ℕ) : width (l+1) = width l * width l := by
  rw [width, width, pow_succ, mul_two, pow_add]

theorem width_pos (l : ℕ) : 0 < width l := by unfold width; positivity

theorem width_even (l : ℕ) : Even (width l) := by
  unfold width
  have hp : 0 < 2^l := by positivity
  obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  exact ⟨2^a, by rw [ha, pow_succ, mul_two]⟩

theorem width_scale (l : ℕ) : (2:ℝ)^(3*l+1) ≤ 16*width l := by
  have he : 3*l+1 ≤ 4+2^l := by
    induction l with
    | zero => decide
    | succ i ih =>
      rcases i with _|_|i
      · decide
      · decide
      rw [pow_succ]
      have hi : 3 ≤ 2^(i+2) := by
        rw [pow_add]
        have : 1 ≤ 2^i := Nat.one_le_pow _ _ (by omega)
        omega
      change 3 ≤ 2^i.succ.succ at hi
      linarith
  have hh : (2:ℝ)^(3*l+1) ≤ 2^(4+2^l) := pow_le_pow_right₀ (by norm_num) he
  rw [pow_add (2:ℝ) 4] at hh
  norm_num [width] at hh ⊢
  exact hh

def price (l m B : ℕ) : ℝ :=
  3*m*log (2*B+1) + (350-300/2^l) * √((m:ℝ)*B/2^l)

theorem price_base (m B : ℕ) : 18*√((m:ℝ)*B) ≤ price 0 m B := by
  have hl : 0 ≤ log (2*(B:ℝ)+1) := log_nonneg (by linarith [(Nat.cast_nonneg (α := ℝ) B)])
  unfold price
  norm_num
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hl, mul_nonneg (Real.sqrt_nonneg m) (Real.sqrt_nonneg B)]

theorem gain (l b m B : ℕ) (hm : b * width l = 2*m) :
    √((b:ℝ)*B) ≤ 4/2^l * √((m:ℝ)*B/2^l) := by
  have hb : (b:ℝ) * (2:ℝ)^(3*l) ≤ 16*m := by
    have he : (b:ℝ) * width l = 2*m := by exact_mod_cast hm
    have hh := mul_le_mul_of_nonneg_left (width_scale l) (Nat.cast_nonneg (α := ℝ) b)
    rw [pow_succ] at hh
    nlinarith
  rw [sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  rw [mul_comm 3 l, pow_mul] at hb
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α := ℝ) B)]

theorem price_step (l b m B : ℕ) (hm : b * width l = 2*m) :
    36*√((b:ℝ)*B) + price l m B + 3*m*log (2*B+1) ≤ price (l+1) (2*m) B := by
  unfold price
  push_cast
  rw [pow_succ, show 2*(m:ℝ)*B/(2^l*2) = m*B/2^l by ring]
  have h := gain l b m B hm
  have h0 : 0 ≤ √((m:ℝ)*B/2^l) := sqrt_nonneg _
  have ht : 0 < (2:ℝ)^l := by positivity
  have h1 : 36*√((b:ℝ)*B) ≤ 150/2^l * √((m:ℝ)*B/2^l) := by
    calc
      _ ≤ 36*(4/2^l * √((m:ℝ)*B/2^l)) := by gcongr
      _ ≤ _ := by rw [← mul_assoc, ← mul_div_assoc]; gcongr; norm_num
  convert add_le_add_left h1 (3*(m:ℝ)*log (2*B+1) +
    (350-300/2^l) * √((m:ℝ)*B/2^l) + 3*m*log (2*B+1)) using 1 <;> ring

end
end SmalePugh.Proof.Fusion
end

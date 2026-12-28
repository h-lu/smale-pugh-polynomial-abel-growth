module

public import SmalePugh.Proof.FractionDigits
import Mathlib.Tactic.Linarith

/-!
# A coprime sequence with bounded logarithmic cost
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Fusion
open SmalePugh.Support.Growth
@[expose] public section


open Finset Real

def denom (h : ℕ) (i : Fin h) := 1 + h.factorial * (2^h + i.val)
def common (h : ℕ) := ∏ i, denom h i
def cap (h : ℕ) := 8*(2*h)^h

variable {h n : ℕ}

theorem denom_big (i : Fin h) : 2^h < denom h i := by
  have hf := Nat.factorial_pos h
  have hl : 2^h ≤ h.factorial * (2^h + i.val) :=
    (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ hf)
  unfold denom
  omega

theorem denom_pos (i : Fin h) : 0 < denom h i := (by positivity : 0 < 2^h).trans (denom_big i)

theorem denom_coprime_aux {i j : Fin h} (hij : i < j) :
    Nat.Coprime (denom h i) (denom h j) := by
  have hc : Nat.Coprime (denom h i) h.factorial :=
    (Nat.coprime_add_mul_left_left _ _ _).mpr (Nat.coprime_one_left _)
  have hd := Nat.dvd_factorial (m := j.val-i.val) (n := h) (by omega) (by omega)
  have he : denom h j = h.factorial * (j.val-i.val) + denom h i := by
    unfold denom
    have he' := Nat.sub_add_cancel (show i.val ≤ j.val from hij.le)
    rw [mul_add h.factorial,mul_add h.factorial]
    have he'' := congrArg (h.factorial * ·) he'
    rw [mul_add] at he''
    omega
  rw [he,Nat.coprime_add_self_right]
  exact hc.mul_right (hc.of_dvd_right hd)

theorem denom_coprime (h : ℕ) :
    Pairwise (fun i j => Nat.Coprime (denom h i) (denom h j)) := by
  intro i j hij
  rcases lt_or_gt_of_ne hij with hi|hi
  · exact denom_coprime_aux hi
  exact (denom_coprime_aux hi).symm

theorem common_big (hh : 0 < h) (hn : n ≤ h^2) : 2^n < common h := by
  calc
    _ ≤ 2^(h^2) := Nat.pow_le_pow_right (by decide) hn
    _ = (2^h)^h := by rw [sq,pow_mul]
    _ < (2^h+1)^h := Nat.pow_lt_pow_left (Nat.lt_succ_self _) hh.ne'
    _ = ∏ _ : Fin h, (2^h+1) := by simp
    _ ≤ common h := prod_le_prod (fun i _ => denom_big i)

theorem cap_ge (hh : 0 < h) : 4 ≤ cap h := by
  unfold cap
  have : 0 < (2*h)^h := by positivity
  omega

theorem denom_bound (i : Fin h) : 2*denom h i ≤ cap h := by
  have hh : 0 < h := Nat.zero_lt_of_lt i.isLt
  have hi : 2^h + i.val ≤ 2*2^h := by have := Nat.lt_two_pow_self (n := h); omega
  have he : h.factorial * (2^h+i.val) ≤ 2 * (2*h)^h := by
    apply (Nat.mul_le_mul (Nat.factorial_le_pow h) hi).trans
    rw [mul_pow]
    exact le_of_eq (by ring)
  have : 0 < (2*h)^h := by positivity
  unfold denom cap
  omega

theorem log_cap (hh : 0 < h) :
    log (cap h) ≤ 4 * (h:ℝ) * log (2*h) := by
  have h1 : (1:ℝ) ≤ h := by exact_mod_cast hh
  have h₂ : log 2 ≤ log (2*h) := log_le_log (by norm_num) (by linarith)
  have h₃ : 0 ≤ log (2*h) := log_nonneg (by linarith)
  unfold cap
  push_cast
  rw [show (8:ℝ) = 2^3 by norm_num,log_mul (by norm_num) (by positivity),
    log_pow,log_pow]
  push_cast
  nlinarith

theorem ceil_radical (hn : 0 < n) :
    0 < ⌈√(n:ℝ)⌉₊ ∧ n ≤ ⌈√(n:ℝ)⌉₊^2 := by
  have he : (n:ℝ) ≤ (⌈√(n:ℝ)⌉₊ : ℝ)^2 :=
    (sq_sqrt (Nat.cast_nonneg _)).symm.le.trans (by gcongr; exact Nat.le_ceil _)
  exact ⟨by positivity,by exact_mod_cast he⟩

end
end SmalePugh.Proof.Fusion
end

module

public import SmalePugh.Proof.GaussianGrid
import Mathlib.Tactic.Linarith

/-!
# Choice of grid width and the three size estimates
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Fusion
open SmalePugh.Support.Growth
@[expose] public section


open Real

theorem pick_width {n : ℕ} (hn : 16 ≤ n) :
    ∃ l, width l ^ 4 ≤ n ∧ n < width l ^ 8 := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨0, by decide, by decide⟩
  | succ n hn ih =>
    obtain ⟨l,hl,hu⟩ := ih
    by_cases h : n+1 < width l ^ 8
    · exact ⟨l, hl.trans (Nat.le_succ _), h⟩
    have h1 : n+1 = width (l+1)^4 := by
      rw [width_step, show (width l * width l)^4 = width l ^8 by ring]
      omega
    refine ⟨l+1, h1.ge, ?_⟩
    have he : 1 < width (l+1) := Nat.one_lt_two_pow (by positivity)
    rw [h1]
    exact pow_lt_pow_right₀ he (by decide)

theorem energy_bound {g w n : ℕ} (hg : 1 ≤ g) (hw : g*g ≤ w) (hn : w*(g*g) ≤ n) :
    edges g * budget g w ≤ 80*n^2 := by
  have hp : bitWidth g w + 1 ≤ 5*w := by
    unfold bitWidth
    nlinarith
  have ht : partWeight g w ≤ (4*w)*(5*w) :=
    Nat.mul_le_mul (by unfold bitWidth; nlinarith) hp
  unfold budget edges
  calc
    _ ≤ g*(g*2)*(g*(g*2)*(4*w*(5*w))) := by gcongr
    _ = 80*(w*(g*g))^2 := by ring
    _ ≤ _ := by gcongr

theorem label_log {n g B : ℝ} (hg : 1 ≤ g) (hn : n ≤ g^8) (hn0 : 0 ≤ n)
    (hb : 0 ≤ B) (hB : B ≤ 80*n^2) :
    log (2*B+1) ≤ 177*g := by
  have hg0 : 0 < g := by linarith
  have hp : n^2 ≤ g^16 := by
    apply le_trans (pow_le_pow_left₀ hn0 hn 2)
    exact le_of_eq (by ring)
  have he : 1 ≤ g^16 := one_le_pow₀ hg
  apply (log_le_log (by positivity) (show 2*B+1 ≤ 161*g^16 by linarith)).trans
  rw [log_mul (by norm_num) (by positivity), log_pow]
  push_cast
  linarith [log_le_sub_one_of_pos (show (0:ℝ) < 161 by norm_num),
    log_le_sub_one_of_pos hg0]

theorem log_scale {l : ℕ} {n g : ℝ} (hg : g = 2^(2^l)) (hn : n ≤ g^8) (hp : 1 < n) :
    √(log n) ≤ 3*g ∧ √(log n) ≤ 3*√((2:ℝ)^l) := by
  have hgl : 1 ≤ g := hg.symm ▸ one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  have hgp : 0 < g := by linarith
  have hx := log_le_log (show 0 < n by linarith) hn
  rw [log_pow] at hx
  push_cast at hx
  constructor
  · rw [sqrt_le_iff]
    exact ⟨by positivity, by nlinarith [log_le_sub_one_of_pos hgp]⟩
  rw [sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [hg, log_pow] at hx
  push_cast at hx
  have h2 : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  nlinarith [show 0 < (2:ℝ)^l by positivity]

end
end SmalePugh.Proof.Fusion
end

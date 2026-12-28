module

public import SmalePugh.Proof.BalancedWords
import Mathlib.Tactic.Linarith

/-!
# Length bounds for analytic encoding of the entire formula
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Fusion
open SmalePugh.Support.Growth
@[expose] public section


open Real

theorem word_bound {s : Shape} (hs : WellFormed s) {h : ℕ} (hh : 0 < h) :
    log (wordLength (spanLength h) (R s) (S s)) ≤ log (S s) + 56 * R s * h := by
  have hp := S_pos hs
  have hl : (spanLength h : ℝ) ≤ 7*h :=
    by exact_mod_cast (show spanLength h ≤ 7*h by unfold spanLength; omega)
  have h2 : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [wordLength,Nat.cast_mul,log_mul (by positivity) (by positivity),Nat.cast_pow,log_pow]
  push_cast
  apply add_le_add_right
  calc
    _ ≤ 8 * (7*(h:ℝ)) * R s * 1 := by gcongr
    _ = _ := by ring

theorem encode_formula_of (hel : ElementaryPowers) : EncodeFormula := by
  refine ⟨56,by norm_num,?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  intro first s f hs hf
  let h := ⌈√(n:ℝ)⌉₊
  have hh : 0 < h := (ceil_radical hn).1
  have hl := (ceil_radical hn).2
  have hp := S_pos hs
  have h₄ := cap_ge hh
  refine ⟨baseIndex first h,common h,wordLength (spanLength h) (R s) (S s),cap h,
    common_big hh hl,by unfold wordLength; positivity,by omega,
    ⟨4*(2*h)^h,by rw [cap]; ring⟩,word_bound hs hh,?_,encode_tree hel first hh hl hs hf⟩
  have hh' : 1 ≤ (h:ℝ) := by exact_mod_cast hh
  have he := mul_nonneg (Nat.cast_nonneg (α := ℝ) h)
    (log_nonneg (show (1:ℝ) ≤ 2*h by linarith))
  have hn' : 0 ≤ (n:ℝ)/h := by positivity
  exact (log_cap hh).trans (by linarith)

end
end SmalePugh.Proof.Fusion
end

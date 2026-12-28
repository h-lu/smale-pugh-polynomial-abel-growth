module

public import SmalePugh.Proof.BernsteinLists
public import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Bernstein arithmetic on a half-open interval
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Bern
open SmalePugh.Support
@[expose] public section

open Polynomial


def arg (x : ℝ) := x/(1-x)
def ev (n : ℕ) (l : Co) (x : ℝ) := (pol l).eval (arg x) * (1-x)^n

variable {x : ℝ}

theorem arg_ident (h : x < 1) : 1+arg x = (1-x)⁻¹ := by
  unfold arg; have hn := (sub_pos.mpr h).ne'
  field_simp; ring

theorem ev_plus (n : ℕ) (a b : Co) (x : ℝ) :
    ev n (plus a b) x = ev n a x + ev n b x := by
  rw [ev,pol_plus,eval_add,add_mul]; rfl

theorem ev_minus (n : ℕ) (a b : Co) (x : ℝ) :
    ev n (minus a b) x = ev n a x - ev n b x := by
  rw [ev,pol_minus,eval_sub,sub_mul]; rfl

theorem ev_times (n : ℕ) (u : ℤ) (a : Co) (x : ℝ) :
    ev n (times u a) x = u * ev n a x := by
  rw [ev,pol_times,eval_mul,eval_C,mul_assoc]; rfl

theorem ev_prod (m n : ℕ) (a b : Co) (x : ℝ) :
    ev (m+n) (prod a b) x = ev m a x * ev n b x := by
  simp only [ev,pol_prod,eval_mul,pow_add]; ring

theorem ev_step (hx : x < 1) (n : ℕ) (a : Co) :
    ev (n+1) (step a) x = ev n a x := by
  rw [ev,pol_step,eval_mul,eval_add,eval_one,eval_X,arg_ident hx,ev,pow_succ]
  have hn := (sub_pos.mpr hx).ne'
  field_simp

theorem ev_shift (hx : x < 1) (n : ℕ) (a : Co) :
    ev (n+1) (0 :: a) x = x*ev n a x := by
  rw [ev,pol_cons,Int.cast_zero,map_zero,zero_add,eval_mul,eval_X,ev,pow_succ,arg]
  have hn := (sub_pos.mpr hx).ne'
  field_simp

theorem ev_binom (hx : x < 1) (n : ℕ) : ev n (binom n) x = 1 := by
  rw [ev,pol_binom,eval_pow,eval_add,eval_one,eval_X,arg_ident hx,← mul_pow,
    inv_mul_cancel₀ (sub_pos.mpr hx).ne',one_pow]

theorem ev_nonneg (hx : x ∈ Ico (0:ℝ) 1) (n : ℕ) {l : Co} (h : ok l = true) :
    0 ≤ ev n l x := mul_nonneg (pol_ok h (div_nonneg hx.1 (sub_nonneg.mpr hx.2.le)))
      (pow_nonneg (sub_nonneg.mpr hx.2.le) _)

theorem ev_le (hx : x ∈ Ico (0:ℝ) 1) (n : ℕ) {a b : Co} (h : ok (minus b a) = true) :
    ev n a x ≤ ev n b x := by simpa only [ev_minus,sub_nonneg] using ev_nonneg hx n h

theorem ev_abs (hx : x ∈ Ico (0:ℝ) 1) (n : ℕ) {a b : Co}
    (h : ok (minus b a) = true ∧ ok (plus b a) = true) : |ev n a x| ≤ ev n b x := by
  have hh := ev_nonneg hx n h.2
  rw [ev_plus] at hh
  exact abs_le.mpr ⟨by linarith,ev_le hx n h.1⟩

theorem arg_deriv (hx : x < 1) : HasDerivAt arg ((1-x)⁻¹^2) x := by
  have hn := (sub_pos.mpr hx).ne'
  convert (hasDerivAt_id' x).div ((hasDerivAt_id' x).const_sub 1) hn using 1
  · rfl
  field_simp; ring

theorem ev_deriv (hx : x < 1) (n : ℕ) (l : Co) :
    HasDerivAt (ev n l) (ev n (diff n l) x) x := by
  have hn := (sub_pos.mpr hx).ne'
  convert (((pol l).hasDerivAt (arg x)).comp x (arg_deriv hx)).mul
    (((hasDerivAt_id' x).const_sub 1).pow n) using 1
  · rfl
  rw [ev,pol_diff]
  simp only [eval_mul,eval_sub,eval_add,eval_one,eval_C,eval_X,arg_ident hx,Function.comp_apply,Pi.pow_apply]
  cases n with
  | zero => simp only [pow_zero,Nat.cast_zero]; field_simp; ring
  | succ n =>
    rw [Nat.add_sub_cancel,pow_succ (1-x) n]
    field_simp
    ring


end
end SmalePugh.Proof.Bern
end

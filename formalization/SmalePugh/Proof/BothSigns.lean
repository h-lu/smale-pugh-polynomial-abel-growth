module

public import SmalePugh.Proof.OuterBudget
public import SmalePugh.Proof.RadicalIntegral
import Mathlib.Tactic.Linarith

/-!
# Combining the two signs on the unbounded part of the real domain
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Match
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open scoped unitInterval ContDiff
open Polynomial


open PF Cubic.Kernels
variable {k : ℝ} {v : Dir} (S : Shots k) (R : Shots (-k))

def Outer (v : Dir) (n : ℕ∞) : Prop :=
  ∀ᶠ T in atTop, ∀ᶠ p in 𝓝 (pin v), S.number p T + R.number p T ≤ n

theorem outer_empty (ha : v.1 ≠ 0) (hv : v.2 = 0) : Outer S R v 3 := by
  have hn (k : ℝ) (hk : k ≠ 0) (y : ℝ) (_ : 0 ≤ y) :
      2*k*v.1 + level v.2 y ≠ 0 := by simp [level,F,numer,hv,ha,hk]
  refine Eventually.of_forall fun T => ?_
  filter_upwards [S.no_zeros (hn _ S.ne) T,R.no_zeros (hn _ R.ne) T] with p hp hr
  rw [hp,hr,zero_add]; exact zero_le

theorem outer_zero (hv : v.2 ≠ 0) (hb : v.2 0 = 0) : Outer S R v 3 := by
  have h := S.regular
  have hu := h.one hv hb
  filter_upwards [eventually_gt_atTop 0,h.zero_final hv hb] with T ht hh
  have h₁ := S.negative_end (v := v) h ht
  have h₂ := R.negative_end (v := v) h ht
  by_cases hneg : (2*k*v.1+level v.2 T)*combo S.kernel v.2 T < 0
  · filter_upwards [h₁ hneg,R.bound h v T] with p hp hr
    exact (add_le_add (hp.trans hu) (hr.trans (add_le_add hu le_rfl))).trans (by decide)
  have hneg' : (2*(-k)*v.1+level v.2 T)*combo S.kernel v.2 T < 0 := by linarith
  filter_upwards [S.bound h v T,h₂ hneg'] with p hp hr
  exact (add_le_add (hp.trans (add_le_add hu le_rfl)) (hr.trans hu)).trans (by decide)

theorem outer_two (hv : v.2 ≠ 0) (ha : v.1 = 0) (hb : v.2 0 = 0) : Outer S R v 2 := by
  have h := S.regular
  have hu := h.one hv hb
  filter_upwards [eventually_gt_atTop 0,h.zero_final hv hb] with T ht hh
  filter_upwards [S.negative_end (v := v) h ht (by simpa only [ha,mul_zero,zero_add] using hh),
    R.negative_end (v := v) h ht (by simpa only [ha,mul_zero,zero_add] using hh)] with p hp hr
  exact (add_le_add (hp.trans hu) (hr.trans hu)).trans (by decide)

theorem outer_positive (hb : 0 < v.2 0) : Outer S R v 4 := by
  have h := S.regular
  by_cases hz : 0 ≤ v.2 2
  · have hu := h.positive_one hb hz
    refine Eventually.of_forall fun T => ?_
    filter_upwards [S.bound h v T,R.bound h v T] with p hp hr
    have hh := add_le_add hu (le_refl (1:ℕ∞))
    exact (add_le_add (hp.trans hh) (hr.trans hh)).trans (by decide)
  have hv : v.2 ≠ 0 := fun e => by rw [e] at hb; exact lt_irrefl _ hb
  have hu := add_le_add (h.two hv) (le_refl (1:ℕ∞))
  have hc := level_grows hb
  filter_upwards [eventually_gt_atTop 0,hc.eventually (eventually_gt_atTop (-(2*k*v.1))),
    hc.eventually (eventually_gt_atTop (-(2*(-k)*v.1)))] with T ht he he'
  by_cases ha : 0 ≤ 2*k*v.1
  · have h₁ := S.positive_end (v := v) h ht (by linarith) (fun _ hy hj =>
      add_pos_of_nonneg_of_pos ha (h.critical_positive hb (not_le.mp hz) hy hj))
    filter_upwards [h₁,R.bound h v T] with p hp hr
    exact (add_le_add hp (hr.trans hu)).trans (by decide)
  have h₂ := R.positive_end (v := v) h ht (by linarith) (fun _ hy hj =>
    add_pos_of_nonneg_of_pos (by linarith) (h.critical_positive hb (not_le.mp hz) hy hj))
  filter_upwards [S.bound h v T,h₂] with p hp hr
  exact (add_le_add (hp.trans hu) hr).trans (by decide)

theorem level_nonzero (hv : v.2 2 ≠ 0) (hb : v.2 0 = 0) (hu : v.2 1 = 0) (y : ℝ) :
    level v.2 y ≠ 0 := by
  have he := Radical.radicalNonvanishing (y^2) 1 one_ne_zero (fun t ht => by
    rw [one_mul]; exact add_nonneg (sq_nonneg y) (W_bounds ht).1)
  rw [level,F]
  simpa [numer,hb,hu,intL,intervalIntegral.integral_const_mul,mul_assoc] using
    mul_ne_zero hv he

theorem outer_pure (hv : v.2 2 ≠ 0) (ha : v.1 = 0)
    (hb : v.2 0 = 0) (hu : v.2 1 = 0) : Outer S R v 0 := by
  have hn (k : ℝ) (y : ℝ) (_ : 0 ≤ y) :
      2*k*v.1 + level v.2 y ≠ 0 := by simpa [ha] using level_nonzero hv hb hu y
  refine Eventually.of_forall fun T => ?_
  filter_upwards [S.no_zeros (hn _) T,R.no_zeros (hn _) T] with p hp hr
  rw [hp,hr,zero_add]

end
end SmalePugh.Proof.Match
end

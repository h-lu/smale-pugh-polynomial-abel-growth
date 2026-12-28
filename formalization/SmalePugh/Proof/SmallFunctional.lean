module

public import SmalePugh.Proof.GapMatrix
import Mathlib.Tactic.Linarith

/-!
# The signed small-amplitude integral and its polynomial variation
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Scales
open SmalePugh.Support
@[expose] public section


open Polynomial Support.Moments Real

def leading (H : Polynomial ℝ) (k : ℕ) := H.derivative * H^(k+1)

def bend (H S : Polynomial ℝ) := (H^2 * S).derivative

def root (H : Polynomial ℝ) (z t : ℝ) := √(z+H.eval t ^ 2)

def integrand (H : Polynomial ℝ) (k : ℕ) (T B : Polynomial ℝ) (z t : ℝ) :=
  B.eval t * root H z t +
    (leading H k).eval t * H.eval t ^ 2 * T.eval t / root H z t

def functional (H : Polynomial ℝ) (k : ℕ) (T B : Polynomial ℝ) (z : ℝ) :=
  ∫ t in (0:ℝ)..1, integrand H k T B z t

def basic (H B : Polynomial ℝ) (z : ℝ) :=
  ∫ t in (0:ℝ)..1, B.eval t * root H z t

variable {H S T B : Polynomial ℝ} {k : ℕ} {z : ℝ}

@[fun_prop] theorem root_cont (H : Polynomial ℝ) (z : ℝ) : Continuous (root H z) := by
  unfold root; fun_prop

theorem root_pos (H : Polynomial ℝ) (hz : 0 < z) (t : ℝ) : 0 < root H z t :=
  sqrt_pos.mpr (by positivity)

theorem root_diff (H : Polynomial ℝ) (hz : 0 < z) (t : ℝ) :
    HasDerivAt (root H z) (H.derivative.eval t * H.eval t / root H z t) t := by
  have ht := (((H.hasDerivAt t).pow 2).const_add z).sqrt (by
    simp only [Pi.pow_apply]; positivity)
  apply ht.congr_deriv
  simp only [root,Pi.pow_apply,Nat.cast_ofNat]
  ring

theorem integrand_cont (H : Polynomial ℝ) (k : ℕ) (T B : Polynomial ℝ) (hz : 0 < z) :
    Continuous (integrand H k T B z) := by
  unfold integrand
  exact Continuous.add (by fun_prop) (Continuous.div (by fun_prop) (root_cont _ _)
    (fun t => (root_pos _ hz t).ne'))

theorem bend_at (H S : Polynomial ℝ) (t : ℝ) (ht : H.eval t = 0) :
    (bend H S).eval t = 0 := by
  simp [bend,sq,derivative_mul,ht]

theorem functional_split (H : Polynomial ℝ) (k : ℕ) (T B : Polynomial ℝ)
    (hS : ends 0 S) (hz : 0 < z) :
    functional H k T (B+bend H S) z = basic H B z + response H (H^k*T-S) z := by
  let r := root H z
  let v := fun t => H.derivative.eval t * H.eval t / root H z t
  have hc : Continuous v :=
    Continuous.div (by fun_prop) (root_cont _ _) (fun t => (root_pos _ hz t).ne')
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 1)
    (u' := v) (fun t _ => root_diff H hz t) (fun t _ => (H^2 * S).hasDerivAt t)
    (hc.intervalIntegrable _ _) ((H^2 * S).derivative.continuous.intervalIntegrable _ _)
  rw [eval_mul,eval_mul,hS.1,hS.2,mul_zero,mul_zero,mul_zero,mul_zero,sub_zero,
    zero_sub,← intervalIntegral.integral_neg] at he
  let f := fun t => B.eval t * r t + (leading H k).eval t * H.eval t ^ 2 * T.eval t / r t
  have hf : Continuous f := integrand_cont H k T B hz
  calc
    _ = (∫ t in (0:ℝ)..1, f t) + (∫ t in (0:ℝ)..1, root H z t * (H^2*S).derivative.eval t) := by
      rw [← intervalIntegral.integral_add (g := fun t => root H z t * (H^2*S).derivative.eval t) (hf.intervalIntegrable _ _)
        (((root_cont _ _).mul (H^2*S).derivative.continuous).intervalIntegrable _ _)]
      exact intervalIntegral.integral_congr fun t _ => by
        simp only [integrand,bend,f,r,eval_add]; ring
    _ = _ := by
      rw [he,← intervalIntegral.integral_add (g := fun t => -(v t * (H^2*S).eval t)) (hf.intervalIntegrable _ _)
        (((hc.mul (H^2*S).continuous).neg).intervalIntegrable _ _),
        basic,response,← intervalIntegral.integral_add (f := fun t => B.eval t * root H z t)
        ((B.continuous.mul (root_cont _ _)).intervalIntegrable _ _)
        ((resp_cont _ _ hz).intervalIntegrable _ _)]
      exact intervalIntegral.integral_congr fun t _ => by
        simp only [f,r,v,density,leading,eval_mul,eval_sub,eval_pow,pow_succ,root]; ring

end
end SmalePugh.Proof.Scales
end

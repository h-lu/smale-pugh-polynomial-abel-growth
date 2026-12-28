module

public import SmalePugh.Proof.ShotDisc
import Mathlib.Tactic.Linarith

/-!
# Truncated inverse transport with its two exact error terms
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Inverse
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Arc
variable {p : Pair} {t : ℝ} {z : ℂ}

def force (p : Pair) (n : ℕ) (s : ℝ) : ℝ :=
  (n+1:ℝ)*p.2.eval s*jet p (n+1) s + n*p.1.eval s*jet p n s

theorem jet_integral (p : Pair) (n : ℕ) (s : ℝ) :
    jet p (n+2) s = ∫ y in (-1:ℝ)..s, -force p n y := by
  rw [jet]
  apply intervalIntegral.integral_congr; intro y _; unfold force; ring

theorem continuous_jet (p : Pair) (n : ℕ) : Continuous (jet p n) := by
  induction n using Nat.twoStepInduction with
  | zero => exact continuous_const
  | one => exact continuous_const
  | more n h h' =>
    have hc : Continuous (fun y => -force p n y) := by
      unfold force
      fun_prop
    apply continuous_iff_continuousAt.mpr
    intro s
    rw [show jet p (n+2) = _ from funext (jet_integral p n)]
    exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).continuousAt

theorem continuous_force (p : Pair) (n : ℕ) : Continuous (force p n) := by
  have h := continuous_jet p n
  have h' := continuous_jet p (n+1)
  unfold force
  fun_prop

theorem jet_derivative (p : Pair) (n : ℕ) (s : ℝ) :
    HasDerivAt (jet p (n+2)) (-force p n s) s := by
  rw [show jet p (n+2) = _ from funext (jet_integral p n)]
  have hc := (continuous_force p n).neg
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

abbrev Trace (t : ℝ) := Arc t (-1) ℂ

def c (p : Pair) (t : ℝ) (n : ℕ) : Trace t :=
  ⟨fun s => (jet p n s : ℂ),Complex.continuous_ofReal.comp
    ((continuous_jet p n).comp continuous_subtype_val)⟩

def residual (p : Pair) (t : ℝ) (n : ℕ) : Trace t :=
  (n+1 : Trace t)*coeff t (-1) p.2*c p t (n+1) + (n : Trace t)*coeff t (-1) p.1*c p t n

theorem rate_jet (p : Pair) (t : ℝ) (n : ℕ) :
    Rate (c p t (n+2)) (-residual p t n) := by
  intro s hs
  have he : out (-residual p t n) s = ((-force p n s : ℝ) : ℂ) := by
    rw [out_mem _ hs]
    simp [residual,force,c]
  rw [he]
  exact (jet_derivative p n s).hasDerivWithinAt.ofReal_comp.congr
    (fun _ hu => out_mem _ hu) (out_mem _ hs)

def approx (p : Pair) (x : Trace t) (n : ℕ) : Trace t :=
  ∑ j ∈ Finset.range (n+2), c p t j * x^j

def error (p : Pair) (x : Trace t) (n : ℕ) : Trace t :=
  residual p t n + (n+1 : Trace t)*coeff t (-1) p.1*c p t (n+1)*x

theorem rate_pow {x g : Trace t} (h : Rate x g) (n : ℕ) :
    Rate (x^(n+1)) ((n+1)*x^n*g) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ x (n+1)]
    apply (ih.mul h).congr
    push_cast
    ring

theorem rate_approx {x : Trace t} (hx : IVP (coeff t (-1) p.1) (coeff t (-1) p.2) z x)
    (n : ℕ) : Rate (approx p x n) (x^(n+2)*error p x n) := by
  induction n with
  | zero =>
    have h₀ : c p t 0 = 0 := by ext; simp [c,jet]
    have h₁ : c p t 1 = 1 := by ext; simp [c,jet]
    simp only [approx,Finset.sum_range_succ,Finset.sum_range_zero,h₀,h₁,zero_mul,one_mul,pow_one,
      zero_add]
    apply hx.2.congr
    simp [law,error,residual,h₁]
    ring
  | succ n ih =>
    rw [show approx p x (n+1) = approx p x n + c p t (n+2)*x^(n+2) from
      Finset.sum_range_succ _ _]
    apply (ih.add ((rate_jet p t n).mul (rate_pow hx.2 (n+1)))).congr
    unfold law error residual
    push_cast
    ring

end
end SmalePugh.Proof.Inverse
end

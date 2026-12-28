module

public import SmalePugh.Proof.ProfileResponse
public import SmalePugh.Proof.Variation
import Mathlib.Tactic.Linarith

/-!
# Strict first variation of the normalized velocity with the shape parameter
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Kinetics
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Real

variable {j q : ℕ} {first : Bool}

theorem res_sign (hj : Odd j) (q : ℕ) (t : Time) : 0 ≤ res j q t := by
  have h₁ : Even (j-1) := by obtain ⟨k,hk⟩ := hj; exact ⟨k,by omega⟩
  exact mul_nonneg (h₁.pow_nonneg _) (pow_nonneg (den_nonneg (time_mem t)) _)

theorem divisor_deriv (hq : 2 ≤ q) (he : Even q) (hj : Odd j) (first : Bool) (t : Time) :
    ∃ d : ℝ, res j q t ≤ d ∧
      HasDerivAt (fun b => divisor first (den t^q) (form j q b t) 1) d 0 := by
  have h : HasDerivAt (fun b => form j q b t) (res j q t) 0 := by
    simpa only [one_mul] using! (((hasDerivAt_id' (0:ℝ)).mul_const (res j q t)).const_add (t.val^q))
  cases first
  · obtain ⟨hd,hh,hg⟩ := gate_form hq he j t
    have h₁ := rad_pos hd hh hg one_pos
    have h₂ := ((((h.pow 2).const_add (1*(den t^q)^2))).sqrt h₁.ne').add h
    refine ⟨_,?_,h₂⟩
    apply le_add_of_nonneg_left
    have hr := res_sign hj q t
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
    positivity
  exact ⟨_,le_rfl,h.const_add _⟩

namespace Response

variable (R : Response first j q)

def change (p : ℝ × ℝ) := - Secant.diff R.V p

def coeff (p : ℝ × ℝ) := finish (R.change p)

theorem analytic_coeff : AnalyticAt ℝ R.coeff (0,0) := by
  have hc : AnalyticAt ℝ R.change (0,0) := (Secant.analytic_diff_zero R.analytic).neg
  exact ((ContinuousMap.evalCLM ℝ (M := ℝ) (Arc.final (-1) 1)).analyticAt _).comp
    ((Arc.J (a := -1) (b := 1) (K := ℝ)).analyticAt _ |>.comp hc)

theorem change_eq (p : ℝ × ℝ) : p.2 • R.change p = R.V (p.1,0) - R.V p := by
  rw [change,smul_neg,Secant.diff_spec,neg_sub]

theorem change_spec (hq : 2 ≤ q) (he : Even q) (hj : Odd j) (t : Time) :
    ∃ d : ℝ, res j q t ≤ d ∧ R.change (0,0) t =
      density q t * d / (divisor first (den t^q) (form j q 0 t) 1)^2 := by
  let D := fun b => divisor first (den t^q) (form j q b t) 1
  obtain ⟨d,hd,hd'⟩ := divisor_deriv hq he hj first t
  have hp : 0 < D 0 := by
    obtain ⟨hd,hh,hg⟩ := gate_form hq he j t
    exact divisor_pos first hd hh hg one_pos
  have h₁ : HasDerivAt (fun b => R.V (0,b) t) (density q t * (-d / D 0^2)) 0 := by
    apply ((hd'.inv hp.ne').const_mul (density q t)).congr_of_eventuallyEq
    filter_upwards [R.base] with b hb
    rw [hb,compactRHS,core,show nom first 1 = 1 by cases first <;> rfl,one_div]
    rfl
  have hv : HasDerivAt (fun b => R.V (0,b)) (Secant.diff R.V (0,0)) 0 := by
    rw [Secant.diff,dslope_same]
    exact R.analytic.curry_right.differentiableAt.hasDerivAt
  have hv' : HasDerivAt (fun b => R.V (0,b) t) (Secant.diff R.V (0,0) t) 0 :=
    (ContinuousMap.evalCLM ℝ (M := ℝ) t).hasFDerivAt.comp_hasDerivAt _ hv
  refine ⟨d,hd,?_⟩
  rw [change,ContinuousMap.neg_apply,hv'.unique h₁]
  unfold D
  ring

theorem coeff_pos (hq : 2 ≤ q) (he : Even q) (hj : Odd j) : 0 < R.coeff (0,0) := by
  apply Arc.integral_positive (w := R.change (0,0)) (by norm_num)
  · intro t
    obtain ⟨d,hd,ht⟩ := R.change_spec hq he hj t
    have hd' := (res_sign hj q t).trans hd
    have h₀ := den_nonneg (time_mem t)
    rw [ht,density]
    positivity
  let t : Time := ⟨1/2,by norm_num [uIcc]⟩
  have h₁ : 0 < (t:ℝ) := by norm_num [t]
  have h₂ : 0 < den t := by norm_num [t,den]
  obtain ⟨d,hd,ht⟩ := R.change_spec hq he hj t
  have hd' := lt_of_lt_of_le (show 0 < res j q t by unfold res; positivity) hd
  have hp := start_pos hq he first j t
  rw [pathDiv_apply] at hp
  refine ⟨t,?_⟩
  rw [ht,density]
  change 0 < divisor first (den t^q) (form j q 0 t) 1 at hp
  positivity

end Response

end
end SmalePugh.Proof.Kinetics
end

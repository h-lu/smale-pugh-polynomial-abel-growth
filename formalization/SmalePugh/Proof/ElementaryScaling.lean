module

public import SmalePugh.Proof.ShapeDerivative
public import SmalePugh.Proof.WordSigns
import Mathlib.Tactic.Linarith

/-!
# Dilation of the normalized compact solution to an arbitrary positive input
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Kinetics
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Real Polynomial

def scaleTime (first : Bool) (q : ℕ) (z : ℝ) := z^(κ first/q)

def amplitude (first : Bool) (z : ℝ) := if first then z⁻¹ else √z

def speed (first : Bool) (q : ℕ) (z c : ℝ) := c * scaleTime first q z * amplitude first z / z

def depth (first : Bool) (j q : ℕ) (z b : ℝ) := b * scaleTime first q z ^ (j-1) / z^(κ first)

def Q (j q : ℕ) (b : ℝ) : Polynomial ℝ := X^q+C b * X^(j-1)

variable {z b c y : ℝ} {j q : ℕ} {first : Bool}

theorem eval_Q (j q : ℕ) (b v : ℝ) : (Q j q b).eval v = profile j q b v := by
  simp [Q,profile]

theorem kernel_scale (first : Bool) (hz : 0 < z) (x h : ℝ) :
    kernel first (z*x) (z^(κ first)*h) = amplitude first z * kernel first x h := by
  cases first
  · simp only [kernel,κ,amplitude,Bool.false_eq_true,ite_false,← sqrt_eq_rpow,
      mul_pow,sq_sqrt hz.le,← mul_add,sqrt_mul hz.le]
    ring
  simp only [kernel,κ,amplitude,ite_true,rpow_one,← mul_add,mul_inv]

theorem profile_scale (first : Bool) (hz : 0 < z) (j : ℕ) (hq : 2 ≤ q) (b v : ℝ) :
    (Q j q b).eval v = z^(κ first) *
      (Q j q (depth first j q z b)).eval (v / scaleTime first q z) := by
  have hq' : (q:ℝ) ≠ 0 := by positivity
  have h₁ : scaleTime first q z ^ q = z^(κ first) := by
    rw [scaleTime,← rpow_mul_natCast hz.le,div_mul_cancel₀ _ hq']
  have h₂ : 0 < scaleTime first q z := rpow_pos_of_pos hz _
  have h₃ : 0 < z^(κ first) := rpow_pos_of_pos hz _
  rw [eval_Q,eval_Q,profile,profile,depth,div_pow,h₁,div_pow]
  field_simp

theorem scaled_motion (hz : 0 < z) (hq : 2 ≤ q)
    (h : ClosedMotion first (speed first q z c)
      (profile j q (depth first j q z b)) 1 y) :
    Elementary first (c,Q j q b) z (z*y) := by
  let d := scaleTime first q z
  have hd : 0 < d := rpow_pos_of_pos hz _
  have H : ClosedMotion first (speed first q z c) (Q j q (depth first j q z b)).eval 1 y :=
    by simpa only [funext (eval_Q j q (depth first j q z b))] using h
  obtain ⟨U,hu,hv,hw⟩ := H.elementary
  let X (v : ℝ) := z * U (v/d)
  have hbot : Tendsto X atBot (𝓝 (z*1)) :=
    (hu.comp (tendsto_id.atBot_div_const hd)).const_mul z
  refine ⟨X,by rwa [mul_one] at hbot,(hv.comp (tendsto_id.atTop_div_const hd)).const_mul z,
    fun v => ⟨mul_pos hz (hw _).1,?_⟩⟩
  have hder : HasDerivAt (fun w => w/d) (1/d) v := (hasDerivAt_id' v).div_const _
  have hg := ((hw (v/d)).2.comp v hder).const_mul z
  convert hg using 1
  · rfl
  change c * kernel first (z * U (v/d)) ((Q j q b).eval v) =
    z * (speed first q z c * kernel first (U (v/d)) _ * (1/d))
  rw [profile_scale first hz j hq b v,kernel_scale first hz,speed]
  change c * (amplitude first z * kernel first (U (v/d)) ((Q j q _).eval (v/d))) =
    z * (c*d*amplitude first z/z * _ * (1/d))
  field_simp

theorem speed_depth (first : Bool) (hz : 0 < z) (hj : Odd j) (q : ℕ) (b c : ℝ) :
    z * speed first q z c * depth first j q z b =
      c*b*z^(1+exponent first j q) := by
  have hj' : j ≠ 0 := by obtain ⟨k,hk⟩ := hj; omega
  have h₀ : z^(κ first) ≠ 0 := (rpow_pos_of_pos hz _).ne'
  have he : scaleTime first q z * scaleTime first q z^(j-1) = z^(κ first*j/q) := by
    rw [← pow_succ',Nat.sub_add_cancel (by omega),scaleTime,← rpow_mul_natCast hz.le]
    congr 1
    ring
  calc
    _ = c*b*(amplitude first z/z^(κ first)) *
        (scaleTime first q z * scaleTime first q z^(j-1)) := by
          unfold speed depth
          field_simp
    _ = _ := by
      rw [he,exponent,← add_assoc,Real.rpow_add hz (1+_),← mul_assoc]
      cases first
      · have hs : z ^ ((2:ℝ)⁻¹) = √z := by simp [sqrt_eq_rpow]
        simp [amplitude,κ,hs,(sqrt_pos_of_pos hz).ne']
      norm_num [amplitude,κ]
      exact .inl (.inl (by ring))

end
end SmalePugh.Proof.Kinetics
end

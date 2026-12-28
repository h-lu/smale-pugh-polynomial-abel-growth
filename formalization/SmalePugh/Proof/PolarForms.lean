module

public import SmalePugh.Proof.LensTracking
import Mathlib.Tactic.LinearCombination

/-!
# Recovering a planar velocity from its two coordinate derivatives

At a turn neither the horizontal speed nor the vertical speed is used
as a divisor. The determinant is controlled by interiority of the ray.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Lens
open Support Support.Lens Support.Flow
@[expose] public section

def angular (α : ℝ) (x v : Plane) :=
  (x.2-starZ α)*v.1 - (x.1-1/2)*v.2

def normal (α : ℝ) (x v : Plane) :=
  x.2 * dk x.1 * v.1 - w α x * v.2

variable {α s c : ℝ} {x u v : Plane}

theorem recover_velocity (hD : 0 < D α x) (ha : angular α x u = angular α x v)
    (hn : normal α x u = normal α x v) : u = v := by
  unfold angular at ha
  unfold normal dk at hn
  apply Prod.ext
  · apply mul_left_cancel₀ hD.ne'
    unfold D
    linear_combination w α x * ha - (x.1-1/2)*hn
  · apply mul_left_cancel₀ hD.ne'
    unfold D
    linear_combination x.2 * (1-2*x.1)*ha - (x.2-starZ α)*hn

theorem angular_smul (α a : ℝ) (x v : Plane) : angular α x (a • v) = a * angular α x v := by
  simp only [angular,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]; ring

theorem normal_smul (α a : ℝ) (x v : Plane) : normal α x (a • v) = a * normal α x v := by
  simp only [normal,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]; ring

theorem angular_deriv {r : ℝ → ℝ} {d : ℝ} {K : Set ℝ}
    (h : HasDerivWithinAt r d K s) (α : ℝ) :
    ∃ v : Plane, HasDerivWithinAt (fun t => ray α t (r t)) v K s ∧
      angular α (ray α s (r s)) v = r s^2*sweep α s := by
  have ht := (h.mul (((edgeT_deriv s).sub_const (1/2)).hasDerivWithinAt)).const_add (1/2)
  have hz := (h.mul (((edgeZ_deriv s).sub_const (starZ α)).hasDerivWithinAt)).const_add (starZ α)
  refine ⟨_,ht.prodMk hz,?_⟩
  simp only [angular,ray,sweep]
  ring

theorem polar_deriv {b : ℝ → ℝ} {d : ℝ} {K : Set ℝ}
    (hα : 0 < α) (hb : b s ∈ Ioo 0 (peak α)) (hs : s ∈ K)
    (hK : UniqueDiffWithinAt ℝ K s) (hc : ∀ t ∈ K, b t ∈ Ioo 0 (peak α))
    (h : HasDerivWithinAt b d K s) :
    ∃ v : Plane, HasDerivWithinAt (fun t => point α t (b t)) v K s ∧
      angular α (point α s (b s)) v = radius α s (b s)^2*sweep α s ∧
      (point α s (b s)).2^(α-1) * normal α (point α s (b s)) v = d := by
  have hr := (radius_smooth hα s hb).differentiableAt one_ne_zero
  obtain ⟨v,hv,he⟩ := angular_deriv (hr.hasFDerivAt.comp_hasDerivWithinAt s
    (f := fun u => (u,b u)) ((hasDerivWithinAt_id _ _).prodMk h)) α
  refine ⟨v,hv,he,?_⟩
  have h₁ := level_deriv (α := α) hv (point_inside hα s hb).2.1
  have h₂ (u) (hu : u ∈ K) : b u = level α (point α u (b u)) :=
    (radius_spec hα u (Ioo_subset_Icc_self (hc u hu))).2.symm
  exact UniqueDiffWithinAt.eq_deriv _ hK (h₁.congr h₂ (h₂ s hs)) h

namespace Frame
variable (A : Frame)

def divided (e κ : ℝ) (x : Plane) : Plane :=
  (w A.α x+e*A.R x κ,x.2*(dk x.1+e*A.S x κ))

theorem divided_angular {e κ q : ℝ} (he : x.2 = k x.1*q) (hκ : κ*level A.α x = e) :
    angular A.α x (A.divided e κ x) = k x.1 * A.denominator x q κ := by
  rw [A.denominator_eq he hκ]
  simp only [angular,divided,D,dk]
  ring

theorem divided_normal (e κ : ℝ) {q : ℝ} (hx : inside x) (he : x.2 = k x.1*q) :
    x.2^(A.α-1) * normal A.α x (A.divided e κ x) = e*k x.1 * A.numerator x q κ := by
  rw [mul_assoc e (k _),A.numerator_eq κ he,Real.rpow_sub hx.2.1,Real.rpow_one]
  simp only [normal,divided]
  have hn := hx.2.1.ne'
  field_simp
  ring

end Frame
end
end SmalePugh.Proof.Lens
end

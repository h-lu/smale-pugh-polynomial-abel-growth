module

public import SmalePugh.Proof.PoleSection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Uniqueness and restriction of the inverse graph
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Match
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open scoped unitInterval ContDiff
open Polynomial


theorem linear_end {a b : ℝ} {x g : ℝ → ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) (hz : x a = 0)
    (hd : ∀ s ∈ Icc a b, HasDerivWithinAt x (g s * x s) (Icc a b) s) : x b = 0 := by
  rw [← uIcc_of_le hab] at hg hd
  have hc : ContinuousOn x (uIcc a b) := fun s hs => (hd _ hs).continuousWithinAt
  have hr : Arc.Rate (Arc.restrict hc) (Arc.restrict hg * Arc.restrict hc) := by
    intro s hs
    rw [Arc.out_mem _ hs,ContinuousMap.mul_apply,Arc.restrict_apply,Arc.restrict_apply]
    exact (hd s hs).congr (fun _ ht => Arc.out_mem _ ht) (Arc.out_mem _ hs)
  have h := hr.homogeneous (Arc.final _ _)
  simp only [Arc.restrict_apply,Arc.initial,Arc.final,hz,zero_mul] at h
  exact h

def slopeC (v : Fin 4 → ℝ) (t u : ℝ) : ℝ :=
  v 1 + v 2*(t+u) + v 3*(t^2+t*u+u^2)

theorem slopeC_spec (v : Fin 4 → ℝ) (t u : ℝ) :
    slopeC v t u * (t-u) = (cubic v).eval t - (cubic v).eval u := by
  simp only [Cub.eval_cubic,slopeC]; ring

variable {a k h c y : ℝ} {q : Cubics} {x w : ℝ → ℝ}

theorem Clock.unique (hx : Clock a k ((q,h),c) x) (hw : Clock a k ((q,h),c) w) :
    x 1 = w 1 := by
  let D (x : ℝ → ℝ) (s : ℝ) := den k q (h*s) (x s)
  let g (s : ℝ) := h^2*s*(2*slopeC q.1 (x s) (w s) + k*(h*s)*slopeC q.2 (x s) (w s)) /
    (D x s * D w s)
  have hc {u : ℝ → ℝ} (hu : Clock a k ((q,h),c) u) : ContinuousOn (D u) I := by
    have hf := hu.cont
    unfold D den
    simp only [Cub.eval_cubic]
    fun_prop
  have hn (s : ℝ) (hs : s ∈ I) : D x s * D w s ≠ 0 :=
    mul_ne_zero (right_ne_zero_of_mul (hx.signed s hs).ne')
      (right_ne_zero_of_mul (hw.signed s hs).ne')
  have hg : ContinuousOn g I := by
    have h₁ := hx.cont
    have h₂ := hw.cont
    exact ContinuousOn.div (by unfold slopeC; fun_prop) ((hc hx).mul (hc hw)) hn
  apply sub_eq_zero.mp
  apply linear_end (x := fun s => x s - w s) zero_le_one hg
    (by rw [hx.origin,hw.origin,sub_self])
  intro s hs
  apply ((hx.rate s hs).sub (hw.rate s hs)).congr_deriv
  change -h^2*s / D x s - -h^2*s / D w s = g s * (x s-w s)
  have hn₁ := left_ne_zero_of_mul (hn s hs)
  have hn₂ := right_ne_zero_of_mul (hn s hs)
  unfold g
  field_simp
  have hd : D x s - D w s =
      (2*slopeC q.1 (x s) (w s) + k*(h*s)*slopeC q.2 (x s) (w s)) * (x s-w s) := by
    rw [add_mul,mul_assoc,mul_assoc (k * _),slopeC_spec,slopeC_spec]
    unfold D den
    ring
  linear_combination h^2*s * hd

theorem Clock.shrink (hx : Clock a k ((q,h),c) x) (hh : 0 < h)
    (hy : 0 ≤ y) (hyh : y ≤ h) :
    Clock a k ((q,y),c) (fun s => x (y/h*s)) := by
  have hm : MapsTo (fun s => y/h*s) I I := by
    intro s hs
    exact ⟨mul_nonneg (div_nonneg hy hh.le) hs.1,
      (mul_le_of_le_one_left hs.1 ((div_le_one hh).mpr hyh)).trans hs.2⟩
  have he (s : ℝ) : h*(y/h*s) = y*s := by field_simp
  refine ⟨by simp [hx.origin],fun s hs => hx.same _ (hm hs),?_,?_⟩
  · intro s hs
    simpa only [he] using hx.signed _ (hm hs)
  · intro s hs
    have hd : HasDerivAt (fun t => y/h*t) (y/h) s := by
      simpa using ((hasDerivAt_id' s).const_mul (y/h))
    have hv := (hx.rate _ (hm hs)).comp s hd.hasDerivWithinAt hm
    dsimp only at hv
    rw [he] at hv
    apply hv.congr_deriv
    dsimp only
    field_simp

theorem Clock.touches (hx : Clock a k ((q,h),c) x) (hw : Clock a k ((q,y),c) w)
    (hh : 0 < h) (hy : 0 ≤ y) (hyh : y ≤ h) (hw₁ : w 1 = a) :
    x (y/h) = a := by
  simpa only [mul_one] using ((hx.shrink hh hy hyh).unique hw).trans hw₁

end
end SmalePugh.Proof.Match
end

module

public import SmalePugh.Proof.ClockAgreement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Intersection of every finite shot with the inverse section
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Match
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open scoped unitInterval ContDiff
open Polynomial


variable {a k h c y : ℝ} {q : Cubics} {x z : ℝ → ℝ}

theorem Clock.maps (ha : Edge a) (hx : Clock a k ((q,h),c) x)
    (hh : 0 < h) (hy : 0 ≤ y) (hxy : x (y/h) = a) :
    MapsTo x (Icc (y/h) 1) (uIcc a 0) := by
  have hm : StrictAntiOn (fun s => a*x s) I := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (continuousOn_const.mul hx.cont)
    intro s hs
    rw [interior_Icc] at hs
    have hi : s ∈ I := Ioo_subset_Icc_self hs
    have hd := ((hx.rate s hi).hasDerivAt (Icc_mem_nhds hs.1 hs.2)).const_mul a
    change deriv (fun t => a*x t) s < 0
    rw [hd.deriv]
    change a*(-h^2*s / den k q (h*s) (x s)) < 0
    have hd' : 0 < a / den k q (h*s) (x s) := div_pos_iff.mpr (mul_pos_iff.mp (hx.signed s hi))
    convert mul_neg_of_pos_of_neg hd' (mul_neg_of_neg_of_pos
      (neg_neg_of_pos (sq_pos_of_pos hh)) hs.1) using 1
    ring
  intro s hs
  have hi : s ∈ I := ⟨(div_nonneg hy hh.le).trans hs.1,hs.2⟩
  have he := hm.antitoneOn ⟨div_nonneg hy hh.le,hs.1.trans hs.2⟩ hi hs.1
  rw [hxy] at he
  have ht := hx.same s hi
  rcases ha with rfl | rfl
  · rw [uIcc_of_le (by norm_num)]
    exact ⟨by linarith,by linarith⟩
  · rw [uIcc_of_ge (by norm_num)]
    exact ⟨by linarith,by linarith⟩

def speed (k h : ℝ) (q : Cubics) (t s : ℝ) :=
  -h^2*s/den k q (h*s) t

theorem speed_eq (hk : k^2 = 2) {t s : ℝ} (hs : 0 < s) (hh : 0 < h)
    (hn : den k q (h*s) t ≠ 0) :
    velocity (pair q) t (k/(h*s)) * speed k h q t s = -(k*h)/(h*s)^2 := by
  change ((cubic q.1).eval t * (k/(h*s))^3 + (cubic q.2).eval t * (k/(h*s))^2) * _ = _
  unfold speed
  field_simp
  unfold den
  linear_combination -k*(cubic q.1).eval t * hk

theorem Clock.transport (ha : Edge a) (hk : k^2 = 2) (hx : Clock a k ((q,h),c) x)
    (hh : 0 < h) (hy : 0 < y) (hyh : y ≤ h) (hxy : x (y/h) = a)
    (hz : Solves (pair q) a 0 (k/y) z) : z (x 1) = k/h := by
  let S := Icc (y/h) 1
  let X (s : ℝ) := k/(h*s)
  let A (s : ℝ) := (cubic q.1).eval (x s)
  let B (s : ℝ) := (cubic q.2).eval (x s)
  let V (s : ℝ) := speed k h q (x s) s
  let g (s : ℝ) :=
    (A s*((z (x s))^2 + z (x s)*X s + (X s)^2) + B s*(z (x s)+X s)) * V s
  have hm := hx.maps ha hh hy.le hxy
  have hi : S ⊆ I := Icc_subset_Icc_left (div_nonneg hy.le hh.le)
  have hc := hx.cont.mono hi
  have hA : ContinuousOn A S := (cubic q.1).continuous.comp_continuousOn hc
  have hB : ContinuousOn B S := (cubic q.2).continuous.comp_continuousOn hc
  have hZ : ContinuousOn (fun s => z (x s)) S := hz.2.1.comp hc hm
  have hs (s) (ht : s ∈ S) : 0 < s := lt_of_lt_of_le (div_pos hy hh) ht.1
  have hX : ContinuousOn X S := continuousOn_const.div (continuousOn_const.mul continuousOn_id)
    (fun s ht => (mul_pos hh (hs s ht)).ne')
  have hn (s) (ht : s ∈ S) : den k q (h*s) (x s) ≠ 0 :=
    right_ne_zero_of_mul (hx.signed s (hi ht)).ne'
  have hV : ContinuousOn V S := ContinuousOn.div (by fun_prop)
    ((continuousOn_const.mul hA).add ((continuousOn_const.mul
      (continuousOn_const.mul continuousOn_id)).mul hB)) hn
  have hg : ContinuousOn g S :=
    ((hA.mul (((hZ.pow 2).add (hZ.mul hX)).add (hX.pow 2))).add (hB.mul (hZ.add hX))).mul hV
  have hd (s) (ht : s ∈ S) : HasDerivWithinAt (fun s => z (x s)-X s)
      (g s * (z (x s)-X s)) S s := by
    have dx : HasDerivWithinAt x (V s) S s := (hx.rate _ (hi ht)).mono hi
    have dz := (hz.2.2 _ (hm ht)).comp s dx hm
    have dw : HasDerivAt X (velocity (pair q) (x s) (X s) * V s) s := by
      rw [show velocity (pair q) (x s) (X s) * V s = _ from speed_eq hk (hs s ht) hh (hn s ht)]
      convert (hasDerivAt_const s k).div ((hasDerivAt_id' s).const_mul h)
        (mul_pos hh (hs s ht)).ne' using 1
      ring
    apply (dz.sub dw.hasDerivWithinAt).congr_deriv
    change (A s * z (x s)^3 + B s * z (x s)^2) * V s -
      (A s * X s^3 + B s * X s^2) * V s = _
    unfold g
    ring
  have h₀ : z (x (y/h)) - X (y/h) = 0 := by
    rw [hxy,hz.1]; unfold X; rw [show h*(y/h) = y by field_simp,sub_self]
  simpa [X,sub_eq_zero] using linear_end ((div_le_one hh).mpr hyh) hg h₀ hd

end
end SmalePugh.Proof.Match
end

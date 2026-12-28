module

public import SmalePugh.Proof.ClampedTrack
import Mathlib.Tactic.Linarith

/-!
# Comparison in the direction of an oriented shot
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Kinetics
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Real Scalar

variable {ι : Type} {l : Filter ι} {a b c d r s : ℝ} {S : Set ℝ}
  {F G : ι → RHS} {δ : ι → ℝ}

theorem times_maps (d a b : ℝ) :
    MapsTo (fun u => d*u) (uIcc a b) (uIcc (d*a) (d*b)) := by
  rcases le_total 0 d with h|h
  · exact Monotone.mapsTo_uIcc (fun _ _ he => mul_le_mul_of_nonneg_left he h)
  exact Antitone.mapsTo_uIcc (fun _ _ he => mul_le_mul_of_nonpos_left he h)

theorem divided_maps (hd : d ≠ 0) (a b : ℝ) :
    MapsTo (fun u => u/d) (uIcc (d*a) (d*b)) (uIcc a b) := by
  simpa only [div_eq_inv_mul,inv_mul_cancel_left₀ hd] using times_maps d⁻¹ (d*a) (d*b)

def oriented (d : ℝ) (F : RHS) : RHS := fun t x => F (t/d) x / d

theorem orient_defect (hd : d ≠ 0) (h : Thin l (uIcc a b) S (fun i t x => F i t x - G i t x)) :
    SmallDefect l (fun _ => d*a) (fun _ => d*b) S
      (fun i t x => oriented d (F i) t x - oriented d (G i) t x) := by
  intro ε hε
  filter_upwards [h ε hε] with i hi
  obtain ⟨B,B',hb,he⟩ := hi
  have hh (t : ℝ) : HasDerivAt (fun u => B (u/d)) (B' (t/d)/d) t := by
    convert (hb (t/d)).1.comp t ((hasDerivAt_id' t).div_const d) using 1
    · rfl
    rw [← mul_div_assoc,mul_one]
  have hk (t : ℝ) (ht : t ∈ Icc (d*a) (d*b)) (x : ℝ) (hx : x ∈ S) :
      |oriented d (F i) t x - oriented d (G i) t x| < B' (t/d)/|d| := by
    rw [oriented,oriented,← sub_div,abs_div]
    exact div_lt_div_of_pos_right (he _ (divided_maps hd _ _ (Icc_subset_uIcc ht)) x hx)
      (abs_pos.mpr hd)
  rcases hd.lt_or_gt with h'|h'
  · refine ⟨fun t => ε-B (t/d),fun t => -(B' (t/d)/d),fun t =>
      ⟨(hh t).const_sub _,sub_nonneg.mpr (hb _).2.2.2,
       sub_le_self _ (hb _).2.2.1⟩,fun t ht x hx => ?_⟩
    simpa only [abs_of_neg h',div_neg] using hk t ht x hx
  exact ⟨_,_,fun t => ⟨hh t,(hb _).2.2⟩,by simpa only [abs_of_pos h'] using hk⟩

theorem orient_rate (first : Bool) {A H : ℝ → ℝ} (hd : d ≠ 0) (hab : d*a ≤ d*b)
    (ha : ContinuousOn A (uIcc a b)) (hh : ContinuousOn H (uIcc a b))
    (hp : ∀ t ∈ uIcc a b, 0 ≤ H t) (r s : ℝ) :
    RegularOn (oriented d (rate first A H)) (Icc (d*a) (d*b) ×ˢ Icc r s) := by
  have he : oriented d (rate first A H) = rate first (fun v => A (v/d)/d) (fun v => H (v/d)) := by
    ext t x
    rw [oriented,rate,rate,div_mul_eq_mul_div]
  rw [he,← uIcc_of_le hab]
  exact regular_rate first isCompact_uIcc isCompact_Icc
    ((ha.comp (continuous_id'.div_const _).continuousOn (divided_maps hd a b)).div_const _)
    (hh.comp (continuous_id'.div_const _).continuousOn (divided_maps hd a b))
    (fun t ht => hp _ (divided_maps hd a b ht))

theorem orient_back {f : RHS} {X : ℝ → ℝ} {z : ℝ}
    (hd : d ≠ 0) (h : Follows (oriented d f) (d*a) (d*b) z X) :
    Follows f a b z (fun t => X (d*t)) := by
  refine ⟨h.1,h.2.1.comp (continuous_const.mul continuous_id').continuousOn
    (times_maps d a b),fun t ht => ?_⟩
  have he := (h.2.2 _ (times_maps d a b ht)).comp t
    ((hasDerivAt_id' t).const_mul d).hasDerivWithinAt (times_maps d a b)
  simpa only [oriented,Function.comp_def,mul_one,mul_div_cancel_left₀ _ hd,div_mul_cancel₀ _ hd]
    using he

end
end SmalePugh.Proof.Kinetics
end

module

public import SmalePugh.Proof.OvalFlight
public import SmalePugh.Proof.ArcFunctions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Limiting angular equation

The first half of a turn traverses the entire Abel segment. The second
half has zero angular rate in the limit. The same identity holds for
the constant forcing, including at the two turning points.
-/

set_option autoImplicit false
noncomputable section
open Real Set Filter Topology
namespace SmalePugh.Proof.Oval
open Arc
@[expose] public section

abbrev Segment := uIcc (0:ℝ) (2*π)
abbrev Path := Arc 0 (2*π) ℝ
def start : Segment := initial 0 (2*π)
def finish : Segment := final 0 (2*π)

theorem segment_eq : uIcc (0:ℝ) (2*π) = Icc (0:ℝ) (2*π) := uIcc_of_le full_turn.le

def time (t : ℝ) := if t ≤ π then phi (-cos t) else 1
def weight (t : ℝ) := (sin t * |sin t| + |sin t|^2)*|sin t| *(3/8)

@[simp] theorem time_zero : time 0 = 0 := by simp [time,pi_pos.le,phi]; norm_num
@[simp] theorem time_pi : time π = 1 := by simp [time,phi]; norm_num
@[simp] theorem time_full : time (2*π) = 1 := ite_eq_right (by linarith [pi_pos])

theorem time_left (t : ℝ) : HasDerivAt (fun s => phi (-cos s)) ((3/4)*sin t^3) t := by
  have hc := (hasDerivAt_cos t).neg
  have h := ((hc.const_mul (3/4)).const_add (1/2)).sub ((hc.pow 3).const_mul (1/4))
  convert h using 1 <;> try rfl
  simp only [Pi.neg_apply,Nat.cast_ofNat,Nat.reduceSub,neg_neg]
  linear_combination (3/4)*sin t * sin_sq_add_cos_sq t

theorem weight_nonneg (t : ℝ) : 0 ≤ weight t := by
  unfold weight
  rcases le_total 0 (sin t) with h | h
  · rw [abs_of_nonneg h]; positivity
  · rw [abs_of_nonpos h]
    exact le_of_eq (by ring)

theorem time_deriv {t : ℝ} (ht : t ∈ Icc 0 (2*π)) : HasDerivAt time (weight t) t := by
  rcases lt_trichotomy t π with h | rfl | h
  · have hw : weight t = 3/4*sin t^3 := by
      rw [weight,abs_of_nonneg (sin_nonneg_of_mem_Icc ⟨ht.1,h.le⟩)]
      ring
    rw [hw]
    exact (time_left t).congr_of_eventuallyEq
      ((ge_mem_nhds h).mono fun s hs => ite_eq_left hs)
  · have h₁ : HasDerivWithinAt time 0 (Iic π) π := by
      have hd := time_left π
      simp only [sin_pi,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,mul_zero] at hd
      exact hd.hasDerivWithinAt.congr (fun _ hs => ite_eq_left hs) (ite_eq_left le_rfl)
    have h₂ : HasDerivWithinAt time 0 (Ici π) π := by
      refine (hasDerivWithinAt_const _ _ (1:ℝ)).congr ?_ time_pi
      intro s hs
      rcases (show π ≤ s from hs).eq_or_lt with rfl | h
      · exact time_pi
      · exact ite_eq_right h.not_ge
    have hh := h₁.union h₂
    rw [Iic_union_Ici,hasDerivWithinAt_univ] at hh
    simpa [weight] using hh
  · have hs : sin t ≤ 0 := by
      rw [← sin_sub_two_pi]
      exact sin_nonpos_of_nonpos_of_neg_pi_le (sub_nonpos.mpr ht.2) (by linarith)
    have hw : weight t = 0 := by rw [weight,abs_of_nonpos hs]; ring
    rw [hw]
    apply (hasDerivAt_const _ (1:ℝ)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with s hs
    exact ite_eq_right (not_le.mpr hs)

theorem time_maps : MapsTo time (uIcc 0 (2*π)) (uIcc 0 1) := by
  rw [segment_eq,uIcc_of_le zero_le_one]
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (f := time) (f' := weight)
    (convex_Icc 0 (2*π))
    (fun _ ht => (time_deriv ht).continuousAt.continuousWithinAt)
    (fun _ ht => (time_deriv (interior_subset ht)).hasDerivWithinAt) (fun t _ => weight_nonneg t)
  intro t ht
  exact ⟨time_zero ▸ hm (left_mem_Icc.mpr full_turn.le) ht ht.1,
    time_full ▸ hm ht (right_mem_Icc.mpr full_turn.le) ht.2⟩

def rate : Path := ⟨fun t => weight t,by unfold weight; fun_prop⟩
def weighted (p : Polynomial ℝ) : Path :=
  ⟨fun t => weight t * p.eval (phi (-cos t)),
    ((by unfold weight; fun_prop : Continuous weight).mul
      (p.continuous.comp (show Continuous (fun t => phi (-cos t)) by unfold phi; fun_prop))).comp
        continuous_subtype_val⟩

theorem weighted_eq (p : Polynomial ℝ) (t : Segment) :
    weighted p t = weight t * p.eval (time t) := by
  change weight t * p.eval (phi (-cos t)) = _
  unfold time
  split
  · rfl
  next h =>
    have ht : (t:ℝ) ≤ 2*π := (show (t:ℝ) ∈ Icc 0 (2*π) by rw [← segment_eq]; exact t.2).2
    have hs : sin t ≤ 0 := by
      rw [← sin_sub_two_pi]
      exact sin_nonpos_of_nonpos_of_neg_pi_le (sub_nonpos.mpr ht) (by linarith)
    rw [weight,abs_of_nonpos hs]
    ring

theorem limiting_path {p : Pair} {r : ℝ} (hr : r ∈ domain p 0) :
    ∃ x : Path, IVP (weighted p.1) (weighted p.2) r x ∧ x finish = ret p 0 r := by
  have ht : ContinuousOn time (uIcc 0 (2*π)) := by
    rw [segment_eq]
    exact fun _ h => (time_deriv h).continuousAt.continuousWithinAt
  have hx := path_solves hr
  let x := restrict (hx.2.1.comp ht time_maps)
  have he (t : Segment) : x t = path p 0 r (time t) := rfl
  refine ⟨x,⟨?_,?_⟩,?_⟩
  · change path p 0 r (time 0) = _
    rw [time_zero,hx.1]
  · intro t ht
    have ht' := time_maps ht
    have hd := (hx.2.2 _ ht').comp t (time_deriv (segment_eq ▸ ht)).hasDerivWithinAt time_maps
    have hv : out (law (weighted p.1) (weighted p.2) x) t =
        velocity p (time t) (path p 0 r (time t)) * weight t := by
      rw [out_mem _ ht]
      simp only [law,ContinuousMap.add_apply,ContinuousMap.mul_apply,ContinuousMap.pow_apply,
        he,weighted_eq,velocity,show ∀ v : ℝ, algebraMap ℝ ℝ v = v from fun _ => rfl]
      ring
    rw [hv]
    exact hd.congr (fun _ h => out_mem x h) (out_mem x ht)
  · change path p 0 r (time (2*π)) = _
    rw [time_full]
    rfl

end
end SmalePugh.Proof.Oval
end

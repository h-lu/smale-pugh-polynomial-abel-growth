module

public import SmalePugh.Proof.OvalSpeed
public import SmalePugh.Proof.Clock
import Mathlib.Tactic.Linarith

/-!
# Realization of an angular solution as one first flight
-/

set_option autoImplicit false
noncomputable section
open Set Real
namespace SmalePugh.Proof
open Support Support.Planar Support.Flow
@[expose] public section

theorem flight_reparam {f g : BiPoly} {σ T : ℝ} {x : ℝ → Plane}
    {sect : Set Plane} {w : ℝ → ℝ} (hT : 0 < T) (hi : x 0 ∈ sect) (he : x T ∈ sect)
    (hdi : (field f g (x 0)).1 ≠ 0) (hde : (field f g (x T)).1 ≠ 0)
    (hn : ∀ t ∈ Ioo 0 T, x t ∉ sect)
    (hw : ContinuousOn w (Icc 0 T)) (hp : ∀ t ∈ Icc 0 T, 0 < w t)
    (hx : ∀ t ∈ Icc 0 T, HasDerivWithinAt x (w t • (σ • field f g (x t))) (Icc 0 T) t) :
    Flight f g σ sect (x 0) (x T) := by
  obtain ⟨S,φ,z,hS,hm,hr,h₀,h₁,hz,hg⟩ :=
    reparametrize (F := fun y => σ • field f g y) hT hw hp hx
  have hl := left_mem_Icc.mpr hT.le
  have ht := right_mem_Icc.mpr hT.le
  refine ⟨hi,he,hdi,hde,S,hS,z,hz,h₁ ▸ (hg T ht).1,?_⟩
  intro s hs
  obtain ⟨t,ht',rfl⟩ := (show s ∈ φ '' Icc 0 T by rw [hr]; exact Ioo_subset_Icc_self hs)
  rw [(hg t ht').1]
  exact hn _ ⟨(hm.lt_iff_lt hl ht').mp (h₀.symm ▸ hs.1),
    (hm.lt_iff_lt ht' ht).mp (h₁.symm ▸ hs.2)⟩

namespace Oval

def sectionSet : Set Plane := {(0 : ℝ)} ×ˢ Iio 0
def height (e : ℝ) (u : Plane) := (u.2^2 - 1)/e

variable {e η δ t h : ℝ} {p : Pair} {f g : BiPoly}

theorem vertical (he : e ≠ 0) : Vertical sectionSet (height e) := by
  refine ⟨⟨0,Iio 0,isOpen_Iio,rfl⟩,?_,?_⟩
  · intro u hu v hv h
    have ha : u.2 < 0 := hu.2
    have hb : v.2 < 0 := hv.2
    have hs : u.2^2 = v.2^2 := sub_left_injective ((div_left_inj₀ he).mp h)
    exact Prod.ext ((show u.1 = 0 from hu.1).trans (show v.1 = 0 from hv.1).symm)
      ((sq_eq_sq_iff_eq_or_eq_neg.mp hs).resolve_right (by linarith))
  · exact ((continuous_snd.pow 2).sub continuous_const).div_const _ |>.continuousOn

theorem full_turn : 0 < 2*π := mul_pos two_pos pi_pos

theorem sin_negative (h : t ∈ Ioo π (2*π)) : sin t < 0 := by
  rw [← sin_sub_two_pi]
  exact sin_neg_of_neg_of_neg_pi_lt (sub_neg.mpr h.2) (by linarith [h.1])

theorem endpoint (ht : t = 0 ∨ t = 2*π) (he : e ≠ 0)
    (hs : 0 < 1+e*h) (hk : 0 < k η (X e t h)) :
    point η e t h ∈ sectionSet ∧ height e (point η e t h) = h ∧
    (vector p δ η e (point η e t h)).1 ≠ 0 := by
  have hz : Z e t h = 0 := by rcases ht with rfl | rfl <;> simp [Z]
  have hx : X e t h = -radius e h := by rcases ht with rfl | rfl <;> simp [X]
  have hr : 0 < radius e h := sqrt_pos.mpr hs
  refine ⟨⟨by simp [point,hz],hx.trans_lt (neg_neg_of_pos hr)⟩,?_,?_⟩
  · simp only [height,point,hx,neg_sq,radius_sq hs,add_sub_cancel_left]
    exact mul_div_cancel_left₀ _ he
  · rw [point_speed he hs hk rfl]
    have ha : 0 < A η e t h := sqrt_pos.mpr hk
    have hw : 0 < speed η e t h := mul_pos (mul_pos two_pos hs) (pow_pos ha _)
    simp only [Prod.smul_fst,smul_eq_mul,hz,mul_zero,zero_mul,add_zero,zero_add,zero_div,
      sub_zero,hx,neg_neg]
    exact (mul_pos hw (mul_pos hr ha)).ne'

theorem no_hit (ht : t ∈ Ioo 0 (2*π)) (hs : 0 < 1+e*h) (hk : 0 < k η (X e t h)) :
    point η e t h ∉ sectionSet := by
  intro hmem
  have hs₀ : sin t = 0 := by
    have h₁ : radius e h * sin t * A η e t h = 0 := hmem.1
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_right (sqrt_pos.mpr hk).ne')).resolve_left
      (sqrt_pos.mpr hs).ne'
  rcases lt_trichotomy t π with hlt | rfl | hgt
  · exact (sin_pos_of_pos_of_lt_pi ht.1 hlt).ne' hs₀
  · have hh : X e π h < 0 := hmem.2
    simp only [X,cos_pi,mul_neg_one,neg_neg] at hh
    exact (sqrt_pos.mpr hs).not_ge hh.le
  · exact (sin_negative ⟨hgt,ht.2⟩).ne hs₀

theorem flight (hv : field f g = vector p δ η e) (he : e ≠ 0) {h : ℝ → ℝ}
    (hh : ∀ t ∈ Icc 0 (2*π), 0 < 1+e*h t ∧ 0 < k η (X e t (h t)) ∧
      HasDerivWithinAt h (angular p δ η e t (h t)) (Icc 0 (2*π)) t) :
    ∃ u v, height e u = h 0 ∧ height e v = h (2*π) ∧ Flight f g 1 sectionSet u v := by
  let x : ℝ → Plane := fun t => point η e t (h t)
  have hc : ContinuousOn h (Icc 0 (2*π)) := fun t ht => (hh t ht).2.2.continuousWithinAt
  have hw : ContinuousOn (fun t => speed η e t (h t)) (Icc 0 (2*π)) := by
    unfold speed A k X radius
    fun_prop
  have hp (t) (ht : t ∈ Icc 0 (2*π)) : 0 < speed η e t (h t) :=
    mul_pos (mul_pos two_pos (hh t ht).1) (pow_pos (sqrt_pos.mpr (hh t ht).2.1) _)
  have hi := hh _ (left_mem_Icc.mpr full_turn.le)
  have hj := hh _ (right_mem_Icc.mpr full_turn.le)
  obtain ⟨hu,h₀,du⟩ := endpoint (p := p) (δ := δ) (Or.inl rfl) he hi.1 hi.2.1
  obtain ⟨hv',h₁,dv⟩ := endpoint (p := p) (δ := δ) (Or.inr rfl) he hj.1 hj.2.1
  refine ⟨x 0,x (2*π),h₀,h₁,flight_reparam (x := x) full_turn hu hv' (by rw [hv]; exact du)
    (by rw [hv]; exact dv) ?_ (hw.inv₀ fun t ht => (hp t ht).ne') (fun t ht => inv_pos.mpr (hp t ht)) ?_⟩
  · intro t ht
    have h' := hh t (Ioo_subset_Icc_self ht)
    exact no_hit ht h'.1 h'.2.1
  · intro t ht
    rw [one_smul,hv]
    exact deriv_point (hh t ht).2.2 he (hh t ht).1 (hh t ht).2.1

end Oval
end
end SmalePugh.Proof
end

module

public import SmalePugh.Proof.TurnOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# The first return to the cut stays between the two tests
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Compress
open Support Support.Flow Support.Lens Support.Compression Support.Planar
@[expose] public section

namespace Turn

def speed (o : Bool) (L c r : ℝ) := quad L c r/cubic r * dir o
def Squeezed (o : Bool) (L c r v : ℝ) :=
  speed o L (-dir o*c) r < v ∧ v < speed o L (dir o*c) r

variable {o : Bool} {L c a b r s t v T : ℝ} {x y : ℝ → ℝ}

theorem Mild.signed (hm : Mild L c) (o : Bool) :
    Mild L (-dir o*c) ∧ Mild L (dir o*c) := by
  simp only [Mild,abs_mul,abs_neg,sign_abs (dir_sign o),one_mul,and_self]
  exact hm

theorem incoming (hm : Mild L c) (hr : r ∈ Ioo (0:ℝ) 1) (hw : r ∈ window (!o))
    (hs : Squeezed o L c r v) : 0 < v := by
  have hn := (hm.signed o).1
  have hu := window_bounds hw
  refine lt_trans ?_ hs.1
  unfold speed
  cases o
  · rw [show dir false = -1 by rfl,mul_neg_one]
    exact neg_pos.mpr (div_neg_of_neg_of_pos (quad_right hn hr (And.left hu).le) (cubic_pos hr))
  rw [show dir true = 1 by rfl,mul_one]
  exact div_pos (quad_left hn hr (And.right hu).le) (cubic_pos hr)

theorem outgoing (hm : Mild L c) (hr : r ∈ Ioo (0:ℝ) 1) (hw : r ∈ window o)
    (hs : Squeezed o L c r v) : v < 0 := by
  have hn := (hm.signed o).2
  have hu := window_bounds hw
  refine lt_trans hs.2 ?_
  unfold speed
  cases o
  · rw [show dir false = -1 by rfl,mul_neg_one]
    exact neg_neg_of_pos (div_pos (quad_left hn hr (And.right hu).le) (cubic_pos hr))
  rw [show dir true = 1 by rfl,mul_one]
  exact div_neg_of_neg_of_pos (quad_right hn hr (And.left hu).le) (cubic_pos hr)

theorem raising (h : ∀ s ∈ Icc a b, HasDerivWithinAt x (y s) (Icc a b) s ∧ 0 < y s) :
    StrictMonoOn x (Icc a b) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun s hs => (h s hs).1.continuousWithinAt)
  intro s hs
  have hd := h s (interior_subset hs)
  rw [(hd.1.hasDerivAt (mem_interior_iff_mem_nhds.mp hs)).deriv]
  exact hd.2

theorem bounds (h₀ : x 0 = 0)
    (hd : ∀ s ∈ Icc 0 T, HasDerivWithinAt x (y s) (Icc 0 T) s)
    (hb : ∀ s ∈ Icc 0 T, run o a s ∈ Ioo (0:ℝ) 1 ∧ Squeezed o L c (run o a s) (y s))
    (ht : t ∈ Ioc 0 T) :
    pot L (-dir o*c) (run o a t) - pot L (-dir o*c) a < x t ∧
    x t < pot L (dir o*c) (run o a t) - pot L (dir o*c) a := by
  have he (b : ℝ) (s) (hs : s ∈ Icc 0 T) :
      HasDerivWithinAt (fun t => pot L b (run o a t))
        (speed o L b (run o a s)) (Icc 0 T) s :=
    ((pot_deriv L b (hb s hs).1).comp s (run_deriv o a s)).hasDerivWithinAt
  have hx := left_mem_Icc.mpr (ht.1.le.trans ht.2)
  have hu := Ioc_subset_Icc_self ht
  have h := raising (x := fun s => x s - pot L (-dir o*c) (run o a s))
    (y := fun s => y s - speed o L (-dir o*c) (run o a s))
    (fun s hs => ⟨(hd s hs).sub (he _ s hs),sub_pos.mpr (hb s hs).2.1⟩) hx hu ht.1
  have h' := raising (x := fun s => pot L (dir o*c) (run o a s) - x s)
    (y := fun s => speed o L (dir o*c) (run o a s) - y s)
    (fun s hs => ⟨(he _ s hs).sub (hd s hs),sub_pos.mpr (hb s hs).2.2⟩) hx hu ht.1
  simp only [run_zero,h₀] at h h'
  constructor <;> linarith

theorem first_zero (hm : Mild L c) (h₀ : x 0 = 0) (hs : 0 < s) (hst : s < T)
    (hd : ∀ u ∈ Icc 0 T, HasDerivWithinAt x (y u) (Icc 0 T) u)
    (hb : ∀ u ∈ Icc 0 T, run o a u ∈ Ioo (0:ℝ) 1 ∧ Squeezed o L c (run o a u) (y u))
    (hw : ∀ u ∈ Icc s T, run o a u ∈ window o)
    (hlo : pot L (-dir o*c) a < pot L (-dir o*c) (run o a s))
    (hhi : pot L (dir o*c) (run o a T) < pot L (dir o*c) a) :
    ∃ t ∈ Ioo s T, x t = 0 ∧ ∀ u ∈ Ioo 0 t, 0 < x u := by
  have hn := hs.trans hst
  have ha := (hb _ (left_mem_Icc.mpr hn.le)).1
  rw [run_zero] at ha
  have hu : Icc s T ⊆ Icc 0 T := Icc_subset_Icc_left hs.le
  have hp (u) (ht : u ∈ Ioc 0 s) : 0 < x u := by
    have hr := run_between o a (Ioc_subset_Icc_self ht)
    rw [run_zero] at hr
    have he := pot_floor (hm.signed o).1 ha (hb s ⟨hs.le,hst.le⟩).1 hlo.le hr
    exact (sub_nonneg.mpr he).trans_lt (bounds h₀ hd hb (show u ∈ Ioc 0 T from
      ⟨ht.1,ht.2.trans hst.le⟩)).1
  have hpos := hp s ⟨hs,le_rfl⟩
  have hneg := (bounds h₀ hd hb (show T ∈ Ioc 0 T from ⟨hn,le_rfl⟩)).2.trans (sub_neg.mpr hhi)
  have hc : ContinuousOn x (Icc 0 T) := fun u h => (hd u h).continuousWithinAt
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' hst.le (hc.mono hu) (show (0:ℝ) ∈ Icc (x T) (x s)
    from ⟨hneg.le,hpos.le⟩)
  refine ⟨t,⟨ht.1.lt_of_ne (by rintro rfl; exact hpos.ne' he),
    ht.2.lt_of_ne (by rintro rfl; exact hneg.ne he)⟩,he,fun u hut => ?_⟩
  rcases le_total u s with h|h
  · exact hp u ⟨hut.1,h⟩
  have hy := raising (x := fun u => -x u) (y := fun u => -y u) (a := s) (b := T)
    (fun r hr => ⟨((hd r (hu hr)).mono hu).neg,neg_pos.mpr
      (outgoing hm (hb r (hu hr)).1 (hw r hr) (hb r (hu hr)).2)⟩)
  have hh := hy (show u ∈ Icc s T from ⟨h,hut.2.le.trans ht.2⟩) ht hut.2
  linarith

end Turn

end
end SmalePugh.Proof.Compress
end

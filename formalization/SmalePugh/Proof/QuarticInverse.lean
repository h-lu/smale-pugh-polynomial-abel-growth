module

public import SmalePugh.Proof.Peaks
import Mathlib.Tactic.Linarith

/-!
# Continuous inverse branches extended by their endpoint values
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Radical
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Polynomial Cub

theorem level_at_critical {x : ℝ} (hx : critical x = 0) :
    Y x = 58*x^2 - 192*x + 960 := by
  unfold critical at hx
  unfold Y
  linear_combination -x*hx

namespace Hills
variable (h : Hills)

theorem bottom : Y h.b ∈ Ioo (0:ℝ) 1000 := by
  rw [level_at_critical (show critical h.b = 0 by simp [h.factor])]
  constructor <;> nlinarith [h.hb.1,h.hb.2]

theorem peak : Y h.c ∈ Ioo (2400:ℝ) 3000 := by
  refine ⟨?_,?_⟩
  · have he := h.down4 (left_mem_Icc.mpr h.right.le)
      (show (7:ℝ) ∈ Icc h.c 10 from ⟨h.hc.2.le,by norm_num⟩) h.hc.2
    exact (by norm_num [Y] : 2400 < Y 7).trans he
  rw [level_at_critical (show critical h.c = 0 by simp [h.factor])]
  nlinarith [h.hc.1,h.hc.2]

theorem top : 6000 < Y h.l := by
  have he := h.down2 (left_mem_Icc.mpr h.lb.le)
    (show (-8:ℝ) ∈ Icc h.l h.b from ⟨h.hl.2.le,by linarith [h.hb.1]⟩) h.hl.2
  exact (by norm_num [Y] : 6000 < Y (-8)).trans he

theorem low : Y h.b < Y h.c := by linarith [h.bottom.2,h.peak.1]
theorem high : Y h.c < Y h.l := by linarith [h.peak.2,h.top]
theorem Ypos : 0 < Y h.l := by linarith [h.top]
theorem peaks : Peaks h.l h.b h.c := by
  refine ⟨h.hl,h.hb,⟨by linarith [h.hc.1],h.hc.2⟩,fun x => ?_,h.bottom.1,h.low,h.high⟩
  simp [(dY x).deriv,h.factor,or_assoc,sub_eq_zero]

end Hills

structure Branch (a b lo hi : ℝ) where
  inv : ℝ → ℝ
  cont : Continuous inv
  mem : ∀ y, inv y ∈ Icc a b
  eq : ∀ y, Y (inv y) = max lo (min hi y)
  inj : InjOn Y (Icc a b)
  range : MapsTo Y (Icc a b) (Icc lo hi)

namespace Branch
variable {a b lo hi : ℝ} (d : Branch a b lo hi)

theorem value {y : ℝ} (hy : y ∈ Icc lo hi) : Y (d.inv y) = y := by
  rw [d.eq,min_eq_right hy.2,max_eq_right hy.1]

theorem recover {x : ℝ} (hx : x ∈ Icc a b) : d.inv (Y x) = x :=
  d.inj (d.mem _) hx (d.value (d.range hx))

theorem cap {x y : ℝ} (hx : x ∈ Icc a b) (he : Y x = max lo (min hi y)) :
    d.inv y = x := d.inj (d.mem _) hx ((d.eq y).trans he.symm)

theorem exists_of_inj (hl : lo ≤ hi) (hf : InjOn Y (Icc a b))
    (hs : Icc lo hi ⊆ Y '' Icc a b) (hr : MapsTo Y (Icc a b) (Icc lo hi)) :
    Nonempty (Branch a b lo hi) := by
  let k := fun y => max lo (min hi y)
  have hk : Continuous k := by unfold k; fun_prop
  choose g hg eg using fun y : ℝ => hs (show k y ∈ Icc lo hi from
    ⟨le_max_left _ _,max_le hl (min_le_left _ _)⟩)
  refine ⟨g,?_,hg,eg,hf,hr⟩
  rw [continuous_iff_isClosed]
  intro S hS
  have he : g ⁻¹' S = k ⁻¹' (Y '' (Icc a b ∩ S)) := by
    ext t
    exact ⟨fun ht => ⟨g t,⟨hg _,ht⟩,eg t⟩,fun ⟨v,hv,ev⟩ =>
      show g t ∈ S from (hf hv.1 (hg _) (ev.trans (eg t).symm)) ▸ hv.2⟩
  rw [he]
  exact ((isCompact_Icc.inter_right hS).image contY).isClosed.preimage hk

theorem up (hab : a ≤ b) (hf : StrictMonoOn Y (Icc a b))
    (ha : Y a = lo) (hb : Y b = hi) : Nonempty (Branch a b lo hi) := by
  subst lo hi
  refine exists_of_inj (hf.monotoneOn (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab)
    hf.injOn (intermediate_value_Icc hab contY.continuousOn) ?_
  exact fun x hx => ⟨hf.monotoneOn (left_mem_Icc.mpr hab) hx hx.1,
    hf.monotoneOn hx (right_mem_Icc.mpr hab) hx.2⟩

theorem down (hab : a ≤ b) (hf : StrictAntiOn Y (Icc a b))
    (ha : Y a = hi) (hb : Y b = lo) : Nonempty (Branch a b lo hi) := by
  subst lo hi
  refine exists_of_inj (hf.antitoneOn (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab)
    hf.injOn (intermediate_value_Icc' hab contY.continuousOn) ?_
  exact fun x hx => ⟨hf.antitoneOn hx (right_mem_Icc.mpr hab) hx.2,
    hf.antitoneOn (left_mem_Icc.mpr hab) hx hx.1⟩

end Branch

structure Inverses (h : Hills) where
  a : Branch (-12) h.l 0 (Y h.l)
  b : Branch h.l h.b (Y h.b) (Y h.l)
  c : Branch h.b h.c (Y h.b) (Y h.c)
  d : Branch h.c 10 0 (Y h.c)

theorem inverses (h : Hills) : Nonempty (Inverses h) :=
  ⟨(Branch.up h.left.le h.up1 leftY rfl).some,
    (Branch.down h.lb.le h.down2 rfl rfl).some,
    (Branch.up h.bc.le h.up3 rfl rfl).some,
    (Branch.down h.right.le h.down4 rfl rightY).some⟩

end
end SmalePugh.Proof.Radical
end

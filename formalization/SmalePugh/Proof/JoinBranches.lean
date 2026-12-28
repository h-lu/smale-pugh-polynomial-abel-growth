module

public import SmalePugh.Proof.BranchChange
import Mathlib.Tactic.Linarith

/-!
# Adding the four oriented branch integrals
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Radical
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Polynomial Cub

open intervalIntegral

theorem clipped_integrals {A B C D : ℝ → ℝ} {o l b c : ℝ}
    (ha : Continuous A) (hb : Continuous B) (hc : Continuous C) (hd : Continuous D)
    (h₁ : EqOn B C (uIcc o b)) (h₂ : EqOn C D (uIcc c l)) :
    (∫ z in o..l, A z-B z+C z-D z) =
      (∫ z in o..l, A z) + (∫ z in l..b, B z) +
      (∫ z in b..c, C z) + (∫ z in c..o, D z) := by
  have h₃ : Continuous (fun z => A z-B z) := ha.sub hb
  have h₄ : Continuous (fun z => A z-B z+C z) := h₃.add hc
  rw [integral_sub (h₄.intervalIntegrable _ _) (hd.intervalIntegrable _ _),
    integral_add (h₃.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
    integral_sub (ha.intervalIntegrable _ _) (hb.intervalIntegrable _ _),
    ← integral_add_adjacent_intervals (hb.intervalIntegrable o b) (hb.intervalIntegrable b l),
    ← integral_add_adjacent_intervals (hc.intervalIntegrable o b) (hc.intervalIntegrable b l),
    ← integral_add_adjacent_intervals (hc.intervalIntegrable b c) (hc.intervalIntegrable c l),
    ← integral_add_adjacent_intervals (hd.intervalIntegrable o c) (hd.intervalIntegrable c l),
    integral_congr h₁,integral_congr h₂,integral_symm l b,integral_symm c o]
  ring

theorem four_intervals {F : ℝ → ℝ} (hf : Continuous F) (a b c d e : ℝ) :
    (∫ t in a..e, F t) = (∫ t in a..b, F t) + (∫ t in b..c, F t) +
      (∫ t in c..d, F t) + (∫ t in d..e, F t) := by
  rw [integral_add_adjacent_intervals (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _),
    integral_add_adjacent_intervals (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _),
    integral_add_adjacent_intervals (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]

namespace Scale
variable {h : Hills} (s : Scale h) (k : Test) (d : Inverses h)

def joined (z : ℝ) := s.pulled k d.a.inv z - s.pulled k d.b.inv z +
    s.pulled k d.c.inv z - s.pulled k d.d.inv z

theorem clipped :
    (∫ z in s.rad 0..s.rad (Y h.l), s.joined k d z) =
      (∫ z in s.rad 0..s.rad (Y h.l), s.pulled k d.a.inv z) +
      (∫ z in s.rad (Y h.l)..s.rad (Y h.b), s.pulled k d.b.inv z) +
      (∫ z in s.rad (Y h.b)..s.rad (Y h.c), s.pulled k d.c.inv z) +
      (∫ z in s.rad (Y h.c)..s.rad 0, s.pulled k d.d.inv z) := by
  refine clipped_integrals (s.pulled_cont k d.a.cont) (s.pulled_cont k d.b.cont)
    (s.pulled_cont k d.c.cont) (s.pulled_cont k d.d.cont) ?_ ?_
  · intro z hz
    obtain ⟨y,hy,rfl⟩ := intermediate_value_uIcc s.cont.continuousOn hz
    rw [uIcc_of_le h.bottom.1.le] at hy
    obtain ⟨hb,hc⟩ := d.below hy.2
    have hy' := Icc_subset_Icc_right (h.low.trans h.high).le hy
    rw [pulled,pulled,s.back hy',hb,hc]
  intro z hz
  obtain ⟨y,hy,rfl⟩ := intermediate_value_uIcc s.cont.continuousOn hz
  rw [uIcc_of_le h.high.le] at hy
  obtain ⟨hc,hd⟩ := d.above hy.1
  have hy' := Icc_subset_Icc_left (h.bottom.1.trans h.low).le hy
  rw [pulled,pulled,s.back hy',hc,hd]

theorem branches :
    (∫ t in (-1:ℝ)..1, s.field k t) =
      -(∫ z in s.rad 0..s.rad (Y h.l), s.joined k d z) := by
  have hl := h.bottom.1.le
  have hc := h.high.le
  rw [show (-1:ℝ) = time (-12) by norm_num [time],show (1:ℝ) = time 10 by norm_num [time],
    four_intervals (s.field_cont k) _ (time h.l) (time h.b) (time h.c),
    s.branch k d.a h.left.le le_rfl le_rfl (.inl ⟨leftY,rfl⟩),
    s.branch k d.b h.lb.le hl le_rfl (.inr ⟨rfl,rfl⟩),
    s.branch k d.c h.bc.le hl hc (.inl ⟨rfl,rfl⟩),
    s.branch k d.d h.right.le le_rfl hc (.inr ⟨rfl,rightY⟩),
    leftY,rightY,s.clipped k d]
  have h₁ : s.boundary k (-12) = 0 := by
    rw [boundary,show time (-12) = -1 by norm_num [time],ml_end.1,zero_mul]
  have h₂ : s.boundary k 10 = 0 := by
    rw [boundary,show time 10 = 1 by norm_num [time],ml_end.2,zero_mul]
  rw [h₁,h₂]; ring

end Scale

end
end SmalePugh.Proof.Radical
end

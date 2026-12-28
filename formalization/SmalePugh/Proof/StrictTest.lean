module

public import SmalePugh.Proof.SeparatingTest
import Mathlib.Tactic.Linarith

/-!
# Nonvanishing of the signed integral of the test polynomial
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Radical
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Polynomial Cub

variable {h : Hills} {d : Inverses h} (s : Scale h) (m : Nodes d)

theorem test_witness :
    ∃ z ∈ uIcc (s.rad 0) (s.rad (Y h.l)),
      d.diff (s.levelAt z) * (test s m).R z ≠ 0 := by
  obtain ⟨y,hy,ht⟩ := exists_between (lt_min h.bottom.1 m.hu)
  obtain ⟨hb,hu⟩ := lt_min_iff.mp ht
  have hh : y ∈ Icc 0 (Y h.l) := ⟨hy.le,(hu.trans (m.huv.trans (m.hvw.trans m.hw))).le⟩
  refine ⟨s.rad y,s.range hh,?_⟩
  rw [s.back hh,Test.R]
  exact mul_ne_zero (d.low_neg ⟨hy,hb.le⟩).ne (mul_ne_zero
    (mul_ne_zero
      (mul_ne_zero (sub_ne_zero.mpr (fun he => hu.ne (s.inj hh
        ⟨m.hu.le,(m.huv.trans (m.hvw.trans m.hw)).le⟩ he)))
        (sub_ne_zero.mpr (fun he => (hu.trans m.huv).ne (s.inj hh
          ⟨(m.hu.trans m.huv).le,(m.hvw.trans m.hw).le⟩ he))))
      (sub_ne_zero.mpr (fun he => ((hu.trans m.huv).trans m.hvw).ne (s.inj hh
        ⟨((m.hu.trans m.huv).trans m.hvw).le,m.hw.le⟩ he))))
    ((test s m).extra_pos (show 0 ≤ s.rad y from Real.sqrt_nonneg _)).ne')

theorem test_integral :
    (∫ z in s.rad 0..s.rad (Y h.l), d.diff (s.levelAt z) * (test s m).R z) ≠ 0 := by
  let f := fun z => d.diff (s.levelAt z) * (test s m).R z
  have hf : Continuous f := (d.cont.comp s.level_cont).mul (test s m).contR
  have hp : ∀ z ∈ uIcc (s.rad 0) (s.rad (Y h.l)), 0 ≤ s.b*f z := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := s.from_range hz
    dsimp [f]
    rw [s.back hy]
    exact signed_test s m hy
  obtain ⟨z,hz,hw⟩ := test_witness s m
  have he := nonzero_integral s.endpoints (continuous_const.mul hf) hp
    ⟨z,hz,mul_ne_zero s.ne hw⟩
  change (∫ z in s.rad 0..s.rad (Y h.l), s.b*f z) ≠ 0 at he
  rw [intervalIntegral.integral_const_mul] at he
  exact right_ne_zero_of_mul he

end
end SmalePugh.Proof.Radical
end

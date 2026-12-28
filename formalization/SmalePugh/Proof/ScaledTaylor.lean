module

public import SmalePugh.Proof.FamilyAlgebra
import Mathlib.Tactic.Linarith

/-!
# Taylor division on all complex directions at zero scale
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Weight
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Cub Inverse Polynomial
open scoped ContDiff


variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {f : P → ℂ → ℂ} {p : P}

def layer (f : P → ℂ → ℂ) : ℕ → P × ℝ → ℂ → ℂ
  | 0, y, z => f y.1 (y.2*z)
  | j+1, y, z => paramDiff (layer f j) y z

theorem layer_family (hf : HolomorphicFamily f p 0) (j : ℕ) (z : ℂ) :
    HolomorphicFamily (layer f j) (p,0) z := by
  induction j with
  | zero =>
    have h := (HolomorphicFamily.state (p,(0:ℝ)) z).real_mul analyticAt_snd
    have g : HolomorphicFamily (fun y : P × ℝ => f y.1) (p,0) ((0:ℝ)*id z) := by
      rw [Complex.ofReal_zero,zero_mul]
      exact hf.comp (u := Prod.fst) analyticAt_fst
    exact HolomorphicFamily.subst (f := fun y : P × ℝ => f y.1) (g := fun y w => y.2 * w) g h
  | succ j ih => exact holomorphic_paramDiff ih ih

open FormalMultilinearSeries Function

def peel (g : ℂ → ℂ) (j : ℕ) : ℂ → ℂ := (swap dslope (0:ℂ))^[j] g

theorem peel_zero {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) (j : ℕ) :
    peel g j 0 = tay g 0 j := by
  rw [peel,← (hg.hasFPowerSeriesAt.has_fpower_series_iterate_dslope_fslope j).coeff_zero 1,
    ← FormalMultilinearSeries.coeff,coeff_iterate_fslope,coeff_ofScalars,zero_add]
  rfl

theorem layer_spec (hf : HolomorphicFamily f p 0) (j : ℕ) (z : ℂ) (t : ℝ) :
    layer f j (p,t) z = z^j * peel (f p) j (t*z) := by
  induction j generalizing t with
  | zero => simp [layer,peel]
  | succ j ih =>
    have he (s : ℝ) (hs : s ≠ 0) :
        layer f (j+1) (p,s) z = z^(j+1) * peel (f p) (j+1) (s*z) := by
      apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hs)
      rw [layer,paramDiff_spec,ih,ih,Complex.ofReal_zero,zero_mul]
      have hd : (s*z) * peel (f p) (j+1) (s*z) =
          peel (f p) j (s*z) - peel (f p) j 0 := by
        simpa only [peel,iterate_succ_apply',swap,sub_zero,smul_eq_mul] using
          sub_smul_dslope (peel (f p) j) 0 (s*z)
      rw [← mul_sub,← hd,pow_succ]; ring
    by_cases ht : t = 0
    · subst t
      have ha := (layer_family hf (j+1) z).joint.continuousAt.comp (x := (0:ℝ))
        (f := fun s => ((p,s),z)) (by fun_prop)
      have hb : ContinuousAt (fun s : ℝ => z^(j+1)*peel (f p) (j+1) (s*z)) 0 := by
        apply continuousAt_const.mul
        apply ContinuousAt.comp (f := fun s : ℝ => (s:ℂ)*z) _ (by fun_prop)
        rw [Complex.ofReal_zero,zero_mul]
        exact (hf.slice.hasFPowerSeriesAt.has_fpower_series_iterate_dslope_fslope
          (j+1)).continuousAt
      exact tendsto_nhds_unique_of_eventuallyEq (ha.continuousWithinAt (s := {0}ᶜ))
        hb.continuousWithinAt (by filter_upwards [self_mem_nhdsWithin] with y hy; exact he y hy)
    exact he t ht

theorem layer_zero (hf : HolomorphicFamily f p 0) (j : ℕ) (z : ℂ) :
    layer f j (p,0) z = tay (f p) 0 j*z^j := by
  rw [layer_spec hf,Complex.ofReal_zero,zero_mul,peel_zero hf.slice,mul_comm]

theorem layer_step (hf : HolomorphicFamily f p 0) (j : ℕ) (z : ℂ) (t : ℝ) :
    layer f j (p,t) z = tay (f p) 0 j*z^j + t*layer f (j+1) (p,t) z := by
  rw [show layer f (j+1) = paramDiff (layer f j) from rfl,paramDiff_spec,
    layer_zero hf,add_sub_cancel]


end
end SmalePugh.Proof.Weight
end

module

public import SmalePugh.Proof.FullAlternative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Interpolation at three levels arbitrarily close to reciprocal zero
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Match
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open scoped unitInterval ContDiff
open Polynomial


open PF Cubic.Kernels

theorem level_mix (v u : Vec) (c y : ℝ) :
    level (v + c • u) y = level v y + c * level u y := by
  have hi (a : Vec) : IntervalIntegrable
      (fun t => (numer a).eval t * Real.sqrt (y^2+W.eval t)) MeasureTheory.volume (-1) 1 :=
    ((numer a).continuous.mul (continuous_const.add W.continuous).sqrt).intervalIntegrable _ _
  simp only [level,F]
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_add (hi v) ((hi u).const_mul c)]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [eval_numer,testFun,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem level_witness {a b : ℝ} (ha : 0 < a) (hab : a < b) {v : Vec} (hv : v ≠ 0) :
    ∃ y ∈ Ioo a b, level v y ≠ 0 := by
  obtain ⟨S⟩ := shots (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2))
  obtain ⟨x,hx,hx'⟩ := exists_between hab
  by_contra! hn
  have he : analyticOrderAt (combo S.kernel v) x = ⊤ := by
    apply analyticOrderAt_eq_top.mpr
    filter_upwards [Ioo_mem_nhds hx hx'] with t ht
    have hp := ha.trans ht.1
    have h₀ : level v =ᶠ[𝓝 t] (fun _ => 0) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using hn _ hs
    have hh := (S.regular.level_rate v hp).deriv.symm.trans h₀.deriv_eq
    rw [deriv_const'] at hh
    exact (mul_eq_zero.mp hh).resolve_left hp.ne'
  exact ((order_le_zeros _ (show x ∈ Ici 0 from (ha.trans hx).le)).trans
    (S.regular.two hv)).trans_lt (by decide : (2:ℕ∞) < ⊤) |>.ne he

def adjust (v u : Vec) (y c : ℝ) : Vec := v + ((c-level v y)/level u y) • u

theorem adjusted (v u : Vec) (y c : ℝ) (hn : level u y ≠ 0) :
    level (adjust v u y c) y = c := by
  rw [adjust,level_mix,div_mul_cancel₀ _ hn]
  ring

theorem unchanged {u : Vec} {x : ℝ} (hu : level u x = 0) (v : Vec) (y c : ℝ) :
    level (adjust v u y c) x = level v x := by
  rw [adjust,level_mix,hu,mul_zero,add_zero]

theorem same_entry (v u : Vec) (y c : ℝ) (i : Idx) (h : u i = 0) :
    adjust v u y c i = v i := by simp [adjust,h]

theorem three_levels {δ : ℝ} (hδ : 0 < δ) :
    ∃ (v : Vec) (a b c : ℝ), 0 < a ∧ a < b ∧ b < c ∧ c < δ ∧
      level v a = 1 ∧ level v b = -1 ∧ level v c = 1 := by
  obtain ⟨a,ha,ha'⟩ := exists_between hδ
  let w : Vec := ![0,0,1]
  have hw : level w a ≠ 0 := level_nonzero (v := (0,w)) one_ne_zero rfl rfl a
  let u := adjust ![0,1,0] w a 0
  have hua : level u a = 0 := adjusted _ _ _ _ hw
  have hu₀ : u 0 = 0 := same_entry _ _ _ _ _ rfl
  have hu₁ : u 1 = 1 := same_entry _ _ _ _ _ rfl
  obtain ⟨b,⟨hab,hb'⟩,hub⟩ := level_witness ha ha' (v := u) (by
    intro e; rw [e] at hu₁; exact zero_ne_one hu₁)
  let t := adjust ![1,0,0] w a 0
  have hta : level t a = 0 := adjusted _ _ _ _ hw
  have ht₀ : t 0 = 1 := same_entry _ _ _ _ _ rfl
  let r := adjust t u b 0
  have hra : level r a = 0 := (unchanged hua _ _ _).trans hta
  have hrb : level r b = 0 := adjusted _ _ _ _ hub
  have hr₀ : r 0 = 1 := (same_entry _ _ _ _ _ hu₀).trans ht₀
  obtain ⟨c,⟨hbc,hc'⟩,hrc⟩ := level_witness (ha.trans hab) hb' (v := r) (by
    intro e; rw [e] at hr₀; exact zero_ne_one hr₀)
  let p := adjust (adjust 0 w a 1) u b (-1)
  exact ⟨adjust p r c 1,a,b,c,ha,hab,hbc,hc',
    (unchanged hra p _ _).trans ((unchanged hua _ _ _).trans (adjusted _ _ _ _ hw)),
    (unchanged hrb p _ _).trans (adjusted _ _ _ _ hub),adjusted _ _ _ _ hrc⟩

end
end SmalePugh.Proof.Match
end

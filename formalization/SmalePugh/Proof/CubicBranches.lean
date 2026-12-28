module

public import SmalePugh.Proof.LensComparisons
public import SmalePugh.Proof.GraphApproximation
import Mathlib.Tactic.Linarith

/-!
# Inverse branches used in the compression

The signed distance r from the middle graph satisfies σF(1+σr)=r(1-r²).
Both orientations can therefore use the very same two inverse functions.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Compress
open Support Support.Lens Support.Compression
@[expose] public section

variable {σ r x y : ℝ}

theorem sign_ne (h : σ ∈ signs) : σ ≠ 0 := left_ne_zero_of_mul_eq_one (sign_sq h)

theorem sign_twice (h : σ ∈ signs) (x : ℝ) : σ*(σ*x) = x := by
  rw [← mul_assoc,sign_sq h,one_mul]

def cubic (r : ℝ) := r*(1-r^2)
def slope (r : ℝ) := 1-3*r^2
def pole (o : Bool) : ℝ := if o then 1 else 0
def window (o : Bool) := {r : ℝ | |r-pole o| < 1/4}
def centerU (σ : ℝ) (o : Bool) := if o then 1+σ else 1

@[fun_prop] theorem cubic_C1 : ContDiff ℝ 1 cubic := by unfold cubic; fun_prop
@[fun_prop] theorem cubic_cont : Continuous cubic := cubic_C1.continuous
@[fun_prop] theorem slope_cont : Continuous slope := by unfold slope; fun_prop

theorem cubic_deriv (r : ℝ) : HasDerivAt cubic (slope r) r := by
  convert (hasDerivAt_id' r).mul (((hasDerivAt_id' r).pow 2).const_sub 1) using 1
  · rfl
  simp only [slope,Pi.pow_apply]
  ring

theorem F_cubic (h : σ ∈ signs) (r : ℝ) : F (1+σ*r) = σ*cubic r := by
  unfold F cubic
  rcases h with h | h <;> change σ = _ at h <;> rw [h] <;> ring

theorem F_slope (h : σ ∈ signs) (r : ℝ) : deriv F (1+σ*r) = slope r := by
  rw [(F_deriv _).deriv,slope]
  rcases h with h | h <;> change σ = _ at h <;> rw [h] <;> ring

theorem centerU_eq (σ : ℝ) (o : Bool) : centerU σ o = 1+σ*pole o := by
  cases o <;> simp [centerU,pole]

theorem in_window (h : σ ∈ signs) {o : Bool} :
    |1+σ*r-centerU σ o| < 1/4 ↔ r ∈ window o := by
  rw [centerU_eq,add_sub_add_left_eq_sub,← mul_sub,abs_mul,sign_abs h,one_mul]
  rfl

theorem window_bounds {o : Bool} (hr : r ∈ window o) :
    if o then 3/4 < r ∧ r < 5/4 else -(1/4) < r ∧ r < 1/4 := by
  cases o <;> simp only [window,pole,ite_false,Bool.false_eq_true,ite_true,mem_ofPred_eq,abs_lt] at *
    <;> constructor <;> linarith

theorem slope_sign {o : Bool} (hr : r ∈ window o) :
    if o then slope r < 0 else 0 < slope r := by
  have h := window_bounds hr
  unfold slope
  cases o <;> simp only [ite_false,Bool.false_eq_true,ite_true] at * <;> nlinarith [h.1,h.2]

theorem slope_ne {o : Bool} (hr : r ∈ window o) : slope r ≠ 0 := by
  have h := slope_sign hr
  split at h
  · exact h.ne
  · exact h.ne'

theorem window_Ioo (o : Bool) : window o = Ioo (pole o-1/4) (pole o+1/4) := by
  ext r
  simp only [window,mem_ofPred_eq,abs_lt,mem_Ioo]
  constructor <;> rintro ⟨h,h'⟩ <;> constructor <;> linarith

theorem cubic_inj (o : Bool) : InjOn cubic (window o) := by
  have hc : Convex ℝ (window o) := by rw [window_Ioo]; exact convex_Ioo _ _
  cases o
  · apply (strictMonoOn_of_deriv_pos hc cubic_cont.continuousOn ?_).injOn
    intro r hr
    rw [(cubic_deriv r).deriv]
    exact slope_sign (interior_subset hr)
  · apply (strictAntiOn_of_deriv_neg hc cubic_cont.continuousOn ?_).injOn
    intro r hr
    rw [(cubic_deriv r).deriv]
    exact slope_sign (interior_subset hr)

def root (o : Bool) := Function.invFunOn cubic (window o)

theorem pole_mem (o : Bool) : pole o ∈ window o := by simp [window]

@[simp] theorem cubic_pole (o : Bool) : cubic (pole o) = 0 := by cases o <;> simp [cubic,pole]

@[simp] theorem root_zero (o : Bool) : root o 0 = pole o := by
  exact (cubic_pole o) ▸ (cubic_inj o).leftInvOn_invFunOn (pole_mem o)

def Good (o : Bool) (x : ℝ) : Prop := root o x ∈ window o ∧ cubic (root o x) = x

theorem good_of_window {o : Bool} (hr : r ∈ window o) (he : cubic r = x) :
    Good o x ∧ root o x = r := by
  subst x
  have h : root o (cubic r) = r := (cubic_inj o).leftInvOn_invFunOn hr
  exact ⟨by rw [Good,h]; exact ⟨hr,rfl⟩,h⟩

theorem good_zero (o : Bool) : Good o 0 := (good_of_window (pole_mem o) (cubic_pole o)).1

theorem Good.local_chart {o : Bool} (h : Good o x) :
    ContDiffAt ℝ 1 (root o) x ∧ ∀ᶠ y in 𝓝 x, Good o y := by
  let g := fun z : ℝ × ℝ => cubic z.2-z.1
  have hc : ContDiff ℝ 1 g := (cubic_C1.comp contDiff_snd).sub contDiff_fst
  have hi : Function.Bijective (fderiv ℝ (fun r => g (x,r)) (root o x)) := by
    have hd : HasDerivAt (fun r => g (x,r)) (slope (root o x)) (root o x) :=
      (cubic_deriv _).sub_const x
    rw [hd.hasFDerivAt.fderiv]
    have hn := slope_ne h.1
    exact ⟨fun _ _ he => mul_right_cancel₀ hn he,fun a => ⟨a/_,div_mul_cancel₀ a hn⟩⟩
  obtain ⟨u,hu,he,hg⟩ := implicit_section hc.contDiffAt one_ne_zero hi
  have hm : window o ∈ 𝓝 (u x) := by
    rw [he]
    exact (show IsOpen (window o) by rw [window_Ioo]; exact isOpen_Ioo).mem_nhds h.1
  have hh : ∀ᶠ y in 𝓝 x, Good o y ∧ root o y = u y := by
    filter_upwards [hu.continuousAt.eventually hm,hg] with y hy hy'
    exact good_of_window hy (sub_eq_zero.mp (hy'.trans (sub_eq_zero.mpr h.2)))
  exact ⟨hu.congr_of_eventuallyEq (hh.mono fun _ h => h.2),hh.mono fun _ h => h.1⟩

theorem Good.smooth {o : Bool} (h : Good o x) : ContDiffAt ℝ 1 (root o) x :=
  h.local_chart.1

theorem Good.derivative {o : Bool} (h : Good o x) :
    HasDerivAt (root o) (slope (root o x))⁻¹ x := by
  have hd := (h.smooth.differentiableAt one_ne_zero).hasDerivAt
  have he := ((cubic_deriv _).comp x hd).congr_of_eventuallyEq
    (f₁ := fun t => t) (h.local_chart.2.mono fun _ h => h.2.symm)
  have hm := he.unique (hasDerivAt_id' x)
  rwa [← inv_eq_of_mul_eq_one_right hm] at hd

theorem good_near (o : Bool) : ∀ᶠ x in 𝓝 0, Good o x := (good_zero o).local_chart.2

theorem root_limit (o : Bool) : Tendsto (root o) (𝓝 0) (𝓝 (pole o)) := by
  simpa only [root_zero] using (good_zero o).smooth.continuousAt.tendsto

theorem Good.inside {o : Bool} (h : Good o x) (hx : 0 < x) :
    root o x ∈ Ioo (0:ℝ) 1 := by
  have hm := window_bounds h.1
  rw [← h.2] at hx
  unfold cubic at hx
  cases o
  · have h : 0 < 1-(root false x)^2 := by
      have hh : -(1/4) < root false x ∧ root false x < 1/4 := hm
      nlinarith [hh.1,hh.2]
    exact ⟨pos_of_mul_pos_left hx h.le,by have h' : root false x < 1/4 := And.right hm; linarith⟩
  have h₀ : 3/4 < root true x := And.left hm
  have hp : 0 < root true x := by linarith
  have hq := pos_of_mul_pos_right hx hp.le
  exact ⟨hp,by nlinarith⟩

end
end SmalePugh.Proof.Compress
end

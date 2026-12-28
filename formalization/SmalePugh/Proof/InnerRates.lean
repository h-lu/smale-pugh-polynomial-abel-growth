module

public import SmalePugh.Proof.ChosenScales
import Mathlib.Tactic.Linarith

/-!
# Cancellation of the leading term and the endpoint variation on elevated levels
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Scales
open SmalePugh.Support
@[expose] public section


open Nodes Polynomial Kinetics Gaps Support.Growth Real

def prim (f : ℝ → ℝ) (t : ℝ) := ∫ x in (0:ℝ)..t, f x

@[simp] theorem prim_zero (f : ℝ → ℝ) : prim f 0 = 0 := by simp [prim]

theorem prim_rate {f : ℝ → ℝ} (hc : Continuous f) : Derives (prim f) f unitSeg :=
  fun _ _ => (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).hasDerivWithinAt

namespace Construction
variable (d : Construction) {z : ℝ}

theorem rate_cancel (hz : 0 < z) (i : Bool) :
    prim ((d.highLevel hz).rate i) 1 = 0 := by
  let f := fun u : ℝ => -sgn i * u^(d.k+1) * √(z+u^2)
  have hf : Continuous f := by unfold f; fun_prop
  have he := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := 1)
    (fun t _ => d.b.H.hasDerivAt t) d.b.H.derivative.continuous.continuousOn hf
  rw [d.b.edge,intervalIntegral.integral_same] at he
  refine Eq.trans ?_ he
  apply intervalIntegral.integral_congr
  intro t _
  simp only [Level.rate,f,highLevel,root,g,leading,Function.comp_apply,eval_mul,eval_pow]
  ring

theorem end_change (hz : 0 < z) (i : Bool) :
    prim ((d.highLevel hz).variation i 0) 1 =
      -sgn i * functional d.b.H d.k d.sm.T d.sm.B z := by
  have hh : Continuous (fun t => sgn i * integrand d.b.H d.k d.sm.T d.sm.B z t) :=
    continuous_const.mul (integrand_cont _ _ _ _ hz)
  have he := d.zero_A
  unfold Nodes.mass at he
  simp only [prim,Level.high_change]
  rw [intervalIntegral.integral_sub
    (f := fun t => d.b.H.eval t*(d.A 0).eval t)
    ((d.b.H.continuous.mul (d.A 0).continuous).intervalIntegrable _ _)
    (hh.intervalIntegrable _ _),he,intervalIntegral.integral_const_mul,
    zero_sub,neg_mul,functional]

end Construction

namespace Chosen
variable {d : Construction} (a : Chosen d) {z : ℝ}

def offset (i : Bool) (z δ : ℝ) := d.shot δ (a.v δ) i z 0 0
def highU (i : Bool) (z δ : ℝ) := (d.drive δ (a.v δ) i z).U (d.h δ) (a.offset i z δ)

theorem offset_start (i : Bool) (z : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    a.offset i z δ 0 = 0 :=
  ((d.drive _ _ _ _).based _ hδ (d.τ_pos hδ) (left_mem_Icc.mpr zero_le_one) 0).1

theorem offset_limit (i : Bool) (hz : 0 < z) :
    TendstoUniformlyOn (a.offset i z) (prim ((d.highLevel hz).rate i)) pointFilter unitSeg :=
  (d.highLevel hz).zeroth_shot tendsto_id a.limit (left_mem_Icc.mpr zero_le_one)
    (prim_rate ((d.highLevel hz).rate_cont i)) (by rw [prim_zero]; exact tendsto_const_nhds)

theorem offset_actual (i : Bool) (hz : 0 < z) :
    ∀ᶠ δ in pointFilter, Correction (d.drive δ (a.v δ) i z) (d.h δ) (d.τ δ)
      (a.offset i z δ) :=
  (d.highLevel hz).actual_shot tendsto_id a.limit (left_mem_Icc.mpr zero_le_one)
    (prim_rate ((d.highLevel hz).rate_cont i)) (by rw [prim_zero]; exact tendsto_const_nhds)

theorem offset_end (i : Bool) (hz : 0 < z) :
    Tendsto (fun δ => a.offset i z δ 1 / d.θ δ) pointFilter
      (𝓝 (-sgn i * functional d.b.H d.k d.sm.T d.sm.B z)) := by
  have ht := ((d.highLevel hz).first_shot tendsto_id a.limit (left_mem_Icc.mpr zero_le_one)
    (i := i) (r := fun _ => 0)
    (prim_rate ((d.highLevel hz).rate_cont i))
    (prim_rate ((d.highLevel hz).var_cont i 0)) (by simp)).tendsto_at
      (right_mem_Icc.mpr zero_le_one)
  simpa only [d.end_change,d.rate_cancel,sub_zero,id_eq,offset] using ht


theorem highU_eq (i : Bool) (z δ t : ℝ) :
    a.highU i z δ t = z + (d.F δ).eval t + 2*d.h δ*a.offset i z δ t := by
  rw [highU,Drive.U,d.drive_eval]

theorem highU_start (i : Bool) (z : ℝ) {δ : ℝ} (hp : 0 < δ) :
    a.highU i z δ 0 = z + (d.P δ).eval 0 ^ 2 := by
  rw [highU_eq,d.F_zero,a.offset_start _ _ hp,mul_zero,add_zero]

theorem highU_large (i : Bool) (hz : d.Z < z) :
    ∀ᶠ δ in pointFilter, ∀ t ∈ unitSeg, d.Z < a.highU i z δ t := by
  have hh := d.hZ.trans hz
  let X := prim ((d.highLevel hh).rate i)
  have hc : Continuous X := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have h := (d.highLevel hh).rate_cont i
    exact (intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
      h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt).continuousAt
  have hX := extend_local (a.offset_limit i hh) hc
  have ht : ∀ᶠ δ in pointFilter, ∀ t ∈ unitSeg,
      d.Z < z + (d.F δ).eval t + 2*d.h δ*extendBy (a.offset i z δ) X t := by
    apply filter_uniform isCompact_Icc
    intro t _
    have hv := ((d.F_limit (tendsto_fst (g := 𝓝 t)) tendsto_snd).const_add z).add
      (((d.h_small.comp tendsto_fst).const_mul 2).mul (hX t))
    rw [mul_zero,zero_mul,add_zero] at hv
    exact hv.eventually (lt_mem_nhds (hz.trans_le (le_add_of_nonneg_right (sq_nonneg _))))
  filter_upwards [ht] with δ he t h
  simpa only [extend_eq h,highU_eq] using he _ h

theorem highU_test (i : Bool) (j : Fin (d.L+1)) :
    ∀ᶠ δ in pointFilter, 0 < ((-1:ℝ)^j.val * -sgn i) *
      (a.highU i (d.sm.w j) δ 1-a.highU i (d.sm.w j) δ 0) := by
  let w := d.sm.w j
  let c := (-1:ℝ)^j.val * -sgn i
  have hc : c ≠ 0 := by unfold c; cases i <;> simp [sgn]
  have ht := a.offset_end i (d.hZ.trans (d.sm.high j))
  rw [d.sm.sign,mul_comm] at ht
  filter_upwards [(ht.const_mul c).eventually (lt_mem_nhds (mul_self_pos.mpr hc)),
    self_mem_nhdsWithin] with δ he hp
  have hd : 0 < δ := hp
  have h : 0 < c*(a.offset i w δ 1/d.θ δ) := he
  rw [← mul_div_assoc] at h
  have hx := (div_pos_iff_of_pos_right (d.θ_pos hd)).mp h
  rw [a.highU_eq,a.highU_eq,a.offset_start _ _ hd,d.F_ends]
  convert mul_pos (mul_pos (by norm_num : (0:ℝ)<2) (d.h_pos hd)) hx using 1
  unfold c w
  ring


end Chosen

end
end SmalePugh.Proof.Scales
end

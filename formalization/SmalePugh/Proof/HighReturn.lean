module

public import SmalePugh.Proof.BoundedLift
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The radial integral and its continuous extension to the boundary
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Lens.Frame
open Support Support.Lens Support.Flow Support.Planar
@[expose] public section

variable (A : Frame) {b : ℝ}

def signal (b t : ℝ) : ℝ := ∫ s in (0:ℝ)..t, A.drive s b 0

def variation (b : ℝ) : ℝ := A.signal b 3

theorem drive_cont (hb : b ∈ Ico 0 (peak A.α)) : Continuous (fun s => A.drive s b 0) := by
  rw [continuous_iff_continuousAt]
  intro s
  exact (A.drive_limit tendsto_id tendsto_const_nhds tendsto_const_nhds
    (Eventually.of_forall fun _ => hb) hb (Or.inr rfl) (by simp)).2

theorem signal_deriv (hb : b ∈ Ico 0 (peak A.α)) (s : ℝ) :
    HasDerivAt (A.signal b) (A.drive s b 0) s :=
  intervalIntegral.integral_hasDerivAt_right ((A.drive_cont hb).intervalIntegrable _ _)
    (A.drive_cont hb).stronglyMeasurable.stronglyMeasurableAtFilter
    (A.drive_cont hb).continuousAt

theorem signal_follows (hb : b ∈ Ico 0 (peak A.α)) :
    Follows (fun s _ => A.drive s b 0) 0 3 0 (A.signal b) :=
  ⟨by simp [signal],fun s _ => (A.signal_deriv hb s).continuousAt.continuousWithinAt,
    fun t _ => (A.signal_deriv hb t).hasDerivWithinAt⟩

theorem variation_cont : ContinuousOn A.variation (Ico 0 (peak A.α)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (b : Ico 0 (peak A.α)) s => A.drive s b.val 0) _ 0 3
  rw [continuous_iff_continuousAt]
  intro x
  exact (A.drive_limit continuous_snd.continuousAt
    (continuous_subtype_val.comp continuous_fst).continuousAt tendsto_const_nhds
    (Eventually.of_forall fun z => z.1.property) x.1.property (Or.inr rfl) (by simp)).2

theorem variation_zero : A.variation 0 = areaLimit A.p A.pos A.α := by
  let C (s : ℝ) := ramp (s-1)
  let F (t : ℝ) := A.edgeLaw t 0
  have hC (s : ℝ) : HasDerivAt C (speed (s-1)) s := by
    simpa [C,Function.comp_def] using
      (ramp_deriv (s-1)).comp s ((hasDerivAt_id' s).sub_const 1)
  have hF : Continuous F := by
    simp only [F,edgeLaw,mul_zero,sub_zero,zero_div]
    split
    · have hc : Continuous (fun t => k t^A.α) :=
        (show Continuous k by unfold k; fun_prop).rpow_const fun _ => Or.inr A.positive.le
      exact hc.neg.mul A.p.2.continuous
    · exact A.p.2.continuous.neg
  unfold variation signal
  rw [intervalIntegral.integral_congr (g := fun s => (F ∘ C) s * speed (s-1))
      (fun s _ => by rw [A.drive_zero,mul_comm]; rfl),
    intervalIntegral.integral_comp_mul_deriv (fun s _ => hC s)
      (speed_cont.comp (continuous_id'.sub continuous_const)).continuousOn hF,
    show C 0 = 0 from ramp_left (by norm_num),show C 3 = 1 from ramp_right (by norm_num)]
  simp only [areaLimit,F,edgeLaw,meanB,mul_zero,sub_zero,zero_div,neg_mul]
  split <;> simp [*,intervalIntegral.integral_neg]

theorem variation_limit :
    Tendsto A.variation (𝓝[>] 0) (𝓝 (areaLimit A.p A.pos A.α)) := by
  rw [← A.variation_zero]
  apply (A.variation_cont 0 (left_mem_Ico.mpr (peak_pos A.positive))).tendsto.mono_left
  exact nhdsWithin_le_of_mem (inter_mem (mem_of_superset self_mem_nhdsWithin
    (Ioi_subset_Ici_self)) (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (peak_pos A.positive))))

end
end SmalePugh.Proof.Lens.Frame
end

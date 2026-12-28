module

public import SmalePugh.Proof.SlowClock
public import SmalePugh.Proof.LensHeight
public import SmalePugh.Proof.LensPolynomial
import Mathlib.Tactic.Linarith

/-!
# A smooth traversal of the unit interval with stationary endpoints
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Lens
open Support Support.Lens
@[expose] public section

theorem k_deriv (t : ℝ) : HasDerivAt k (dk t) t := by
  convert (hasDerivAt_id' t).mul ((hasDerivAt_id' t).const_sub 1) using 1
  · rfl
  unfold dk
  ring

theorem k_square (t : ℝ) : k t = 1/4-(t-1/2)^2 := by unfold k; ring

@[simp] theorem k_zero : k 0 = 0 := by simp [k]
@[simp] theorem k_one : k 1 = 0 := by simp [k]
@[simp] theorem k_mid : k (1/2) = 1/4 := by norm_num [k]

def speed (s : ℝ) := 6 * k (min (max s 0) 1)
def ramp (s : ℝ) := ∫ u in (0:ℝ)..s, speed u

variable {s : ℝ}

@[fun_prop] theorem speed_cont : Continuous speed := by unfold speed k; fun_prop

theorem speed_left (h : s ≤ 0) : speed s = 0 := by simp [speed,max_eq_right h]
theorem speed_right (h : 1 ≤ s) : speed s = 0 := by
  simp [speed,min_eq_right (h.trans (le_max_left s 0))]
theorem speed_middle (h : s ∈ Icc (0:ℝ) 1) : speed s = 6*k s := by
  simp [speed,max_eq_left h.1,min_eq_left h.2]

theorem speed_pos (h : s ∈ Ioo (0:ℝ) 1) : 0 < speed s := by
  rw [speed_middle (Ioo_subset_Icc_self h)]
  exact mul_pos (by norm_num) (k_pos h)

theorem speed_nonneg (s : ℝ) : 0 ≤ speed s := by
  refine mul_nonneg (by norm_num) (k_nonneg ?_)
  exact ⟨le_min (le_max_right _ _) zero_le_one,min_le_right _ _⟩

theorem ramp_deriv (s : ℝ) : HasDerivAt ramp (speed s) s :=
  intervalIntegral.integral_hasDerivAt_right (speed_cont.intervalIntegrable _ _)
    speed_cont.stronglyMeasurable.stronglyMeasurableAtFilter speed_cont.continuousAt

@[fun_prop] theorem ramp_C1 : ContDiff ℝ 1 ramp :=
  contDiff_one_iff_deriv.mpr ⟨fun t => (ramp_deriv t).differentiableAt,
    (show deriv ramp = speed from funext fun t => (ramp_deriv t).deriv).symm ▸ speed_cont⟩

theorem ramp_left (h : s ≤ 0) : ramp s = 0 := by
  rw [ramp,intervalIntegral.integral_congr (g := fun _ => 0),intervalIntegral.integral_zero]
  rw [uIcc_of_ge h]
  exact fun _ hs => speed_left hs.2

theorem ramp_mid (h : s ∈ Icc (0:ℝ) 1) : ramp s = s^2*(3-2*s) := by
  let F (x : ℝ) := x^2*(3-2*x)
  have hd (t : ℝ) (ht : t ∈ uIcc 0 s) : HasDerivAt F (speed t) t := by
    rw [uIcc_of_le h.1] at ht
    rw [speed_middle ⟨ht.1,ht.2.trans h.2⟩]
    convert ((hasDerivAt_id' t).pow 2).mul (((hasDerivAt_id' t).const_mul 2).const_sub 3) using 1
    unfold k
    simp only [Pi.pow_apply]
    ring
  rw [ramp,intervalIntegral.integral_eq_sub_of_hasDerivAt hd (speed_cont.intervalIntegrable _ _)]
  simp [F]

theorem ramp_right (h : 1 ≤ s) : ramp s = 1 := by
  have he : ramp 1 = 1 := by rw [ramp_mid (right_mem_Icc.mpr zero_le_one)]; norm_num
  have hz : (∫ t in (1:ℝ)..s, speed t) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => 0),intervalIntegral.integral_zero]
    rw [uIcc_of_le h]
    exact fun _ ht => speed_right ht.1
  rw [ramp,← intervalIntegral.integral_add_adjacent_intervals
    (speed_cont.intervalIntegrable 0 1) (speed_cont.intervalIntegrable 1 s),hz,add_zero]
  exact he

@[simp] theorem ramp_zero : ramp 0 = 0 := ramp_left le_rfl
@[simp] theorem ramp_one : ramp 1 = 1 := ramp_right le_rfl
@[simp] theorem ramp_half : ramp (1/2) = 1/2 := by
  rw [ramp_mid (by norm_num)]
  norm_num

theorem ramp_mono : Monotone ramp := monotone_of_deriv_nonneg
  (fun t => (ramp_deriv t).differentiableAt)
  (fun t => by rw [(ramp_deriv t).deriv]; exact speed_nonneg _)

theorem ramp_mem (s : ℝ) : ramp s ∈ Icc (0:ℝ) 1 := by
  constructor
  · rcases le_total s 0 with h | h
    · exact (ramp_left h).ge
    · simpa using ramp_mono h
  · rcases le_total 1 s with h | h
    · exact (ramp_right h).le
    · simpa using ramp_mono h

theorem ramp_strict : StrictMonoOn ramp (Icc 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) ramp_C1.continuous.continuousOn
  rw [interior_Icc]
  intro t ht
  rw [(ramp_deriv t).deriv]
  exact speed_pos ht

theorem ramp_pos (h : 0 < s) : 0 < ramp s := by
  rcases le_total 1 s with h' | h'
  · rw [ramp_right h']; exact zero_lt_one
  · simpa using ramp_strict (left_mem_Icc.mpr zero_le_one) ⟨h.le,h'⟩ h

theorem ramp_lt (h : s < 1) : ramp s < 1 := by
  rcases le_total s 0 with h' | h'
  · rw [ramp_left h']; exact zero_lt_one
  · simpa using ramp_strict ⟨h',h.le⟩ (right_mem_Icc.mpr zero_le_one) h

end
end SmalePugh.Proof.Lens
end

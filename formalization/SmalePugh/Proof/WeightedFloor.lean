module

public import SmalePugh.Proof.ScaleLimits
import Mathlib.Tactic.Linarith

/-!
# First variation after weighting the square root by its limiting height
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Scales
open SmalePugh.Support
@[expose] public section


open Real Gaps

variable {α : Type} {l : Filter α} {τ u r θ : α → ℝ} {a b : ℝ}

theorem floor_dist (τ u : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    |r * (floorRoot τ u - r)| ≤ |u - r^2| + τ^2 := by
  calc
    _ ≤ |(floorRoot τ u + r) * (floorRoot τ u - r)| := by
      rw [abs_mul,abs_mul,abs_of_nonneg hr,
        abs_of_nonneg (add_nonneg (floor_nonneg _ _) hr)]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (floor_nonneg _ _)) (abs_nonneg _)
    _ = |max u (τ^2) - r^2| := by
      rw [← sq_sub_sq,floor_sq]
    _ ≤ _ := by
      rcases le_total (τ^2) u with h|h
      · rw [max_eq_left h]; exact le_add_of_nonneg_right (sq_nonneg _)
      rw [max_eq_right h,abs_le]
      constructor <;> linarith [le_abs_self (u-r^2),neg_le_abs (u-r^2),sq_nonneg r,sq_nonneg τ]

theorem floor_base (ht : Tendsto τ l (𝓝 0)) (hu : Tendsto u l (𝓝 (a^2))) (ha : 0 ≤ a) :
    Tendsto (fun i => floorRoot (τ i) (u i)) l (𝓝 a) := by
  have he : floorRoot 0 (a^2) = a := by
    rw [floor_eq (by simpa using sq_nonneg a),sqrt_sq ha]
  exact he ▸ floor_limit ht hu

theorem floor_first (ht : Tendsto τ l (𝓝 0)) (hu : Tendsto u l (𝓝 (a^2)))
    (ha : 0 ≤ a) (hr : Tendsto r l (𝓝 a)) (hr' : ∀ᶠ i in l, 0 ≤ r i)
    (hh : Tendsto (fun i => (u i-r i^2)/θ i) l (𝓝 (2*b)))
    (hs : Tendsto (fun i => τ i ^ 2/θ i) l (𝓝 0)) (hz : a = 0 → b = 0) :
    Tendsto (fun i => r i*(floorRoot (τ i) (u i)-r i)/θ i) l (𝓝 b) := by
  rcases ha.eq_or_lt with h|h
  · have he := hz h.symm
    rw [he,mul_zero] at hh
    have hv := hh.abs.add hs.abs
    rw [abs_zero,zero_add] at hv
    rw [he]
    apply squeeze_zero_norm' _ hv
    filter_upwards [hr'] with i hi
    rw [norm_eq_abs,abs_div,abs_div,abs_div,abs_of_nonneg (sq_nonneg (τ i)),← add_div]
    exact div_le_div_of_nonneg_right (floor_dist _ _ hi) (abs_nonneg _)
  have hv := (floor_base ht hu ha).add hr
  have he := (hr.mul hh).div hv (by positivity)
  rw [show a*(2*b)/(a+a) = b by field_simp; ring] at he
  refine he.congr' ?_
  filter_upwards [(hu.sub (ht.pow 2)).eventually (lt_mem_nhds
    (show (0:ℝ) < a^2-0^2 by simpa using sq_pos_of_pos h)),
      hv.eventually (lt_mem_nhds (show (0:ℝ) < a+a by positivity))]
    with i hi hh'
  have he' : floorRoot (τ i) (u i) ^ 2 = u i := by rw [floor_sq,max_eq_left (sub_pos.mp hi).le]
  rw [Pi.div_apply, div_eq_iff (show floorRoot (τ i) (u i)+r i ≠ 0 from hh'.ne')]
  calc
    _ = r i*((floorRoot (τ i) (u i)^2-r i^2)/θ i) := by rw [he']
    _ = _ := by ring

end
end SmalePugh.Proof.Scales
end

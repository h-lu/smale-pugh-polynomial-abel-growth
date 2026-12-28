module

public import SmalePugh.Proof.PolarForms
import Mathlib.Tactic.FieldSimp

/-!
# Lifting the angular equation to an actual parametrized trajectory
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Lens.Frame
open Support Support.Lens Support.Flow Support.Planar
@[expose] public section

variable (A : Frame) {σ s b e κ r : ℝ} {x : Plane}

theorem invV_pos (hx : inside x) (hκ : 0 < κ) (h : 0 < σ*(1-κ*A.M)) :
    0 < σ*A.invV x κ := by
  rw [invV]
  split
  next hpos =>
    rw [A.unshifted hpos,mul_zero,sub_zero,mul_one] at h
    exact mul_pos h (mul_pos hκ (Real.rpow_pos_of_pos hx.2.1 _))
  next =>
    rw [← mul_div_assoc,div_pos_iff]
    rcases mul_pos_iff.mp h with h | h
    · exact Or.inl ⟨mul_pos h.1 hκ,h.2⟩
    exact Or.inr ⟨mul_neg_of_neg_of_pos h.1 hκ,h.2⟩

theorem invV_mul (hκ : κ*level A.α x = e) (he : 0 < e) (hn : 1-κ*A.M ≠ 0) :
    A.invV x κ * multiplier A.pos e A.M x = 1 := by
  rw [invV,multiplier]
  split
  next =>
    rw [← mul_div_assoc,div_eq_iff he.ne',one_mul, mul_assoc]
    exact hκ
  next h =>
    have h' := A.simple (Bool.eq_false_iff.mpr h)
    rw [level,h',Real.rpow_one] at hκ
    rw [div_mul_eq_mul_div,div_eq_iff hn,one_mul,mul_sub,← mul_div_assoc,hκ,div_self he.ne']

theorem divided_eq (hκ : κ*level A.α x = e) (he : 0 < e) (hn : 1-κ*A.M ≠ 0) :
    A.divided e κ x = A.invV x κ • lens A.c A.pos A.α A.M e x := by
  have hi := A.invV_mul hκ he hn
  simp only [divided,R,S,ev,lens,Prod.smul_mk,smul_eq_mul]
  apply Prod.ext <;> dsimp only
  · linear_combination -(w A.α x+e*val A.c.R₀ x.1 x.2)*hi
  · linear_combination -x.2*(dk x.1+e*val A.c.S₀ x.1 x.2)*hi

def duration (s c κ : ℝ) :=
  radius A.α s c ^ 2 * sweep A.α s / (k (point A.α s c).1 * A.den s c κ)

theorem reconstruct {c : ℝ} (hs : A.safe s c κ) (hκ : κ*c = e) {v : Plane}
    (ha : angular A.α (point A.α s c) v = radius A.α s c ^ 2*sweep A.α s)
    (hn : (point A.α s c).2^(A.α-1) * normal A.α (point A.α s c) v = e*A.drive s c κ) :
    v = A.duration s c κ • A.divided e κ (point A.α s c) := by
  have hc := hs.1
  have hi := point_inside A.positive s hc
  have hpos := hs.2.2
  have hk := hi.kpos
  have hr := (A.ratio_spec s (Ioo_subset_Ico_self hc)).2
  have hκ' : κ*level A.α (point A.α s c) = e := by
    rwa [(radius_spec A.positive s (Ioo_subset_Icc_self hc)).2]
  apply recover_velocity (D_pos A.positive hi (point_ne A.positive s (Ioo_subset_Ico_self hc)))
  · rw [ha,angular_smul,A.divided_angular hr hκ',duration]
    exact (div_mul_cancel₀ _ (mul_pos hk hpos).ne').symm
  · apply mul_left_cancel₀ (Real.rpow_pos_of_pos hi.2.1 (A.α-1)).ne'
    rw [hn,normal_smul,mul_left_comm _ (A.duration _ _ _),A.divided_normal e κ hi hr,
      duration,drive]
    field_simp

variable {y : ℝ → ℝ}

def position (b e : ℝ) (y : ℝ → ℝ) (s : ℝ) := point A.α s (b+e*y s)
def rate (b e : ℝ) (y : ℝ → ℝ) (s : ℝ) :=
  A.duration s (b+e*y s) (e/(b+e*y s)) *
    A.invV (A.position b e y s) (e/(b+e*y s))

theorem lift_derivative (he : 0 < e) (hy : Follows (A.motion b e) 0 3 r y)
    (hs : ∀ t ∈ Icc (0:ℝ) 3, A.valid b e t (y t)) (ht : s ∈ Icc (0:ℝ) 3) :
    HasDerivWithinAt (A.position b e y)
      (A.rate b e y s • lens A.c A.pos A.α A.M e (A.position b e y s)) (Icc 0 3) s := by
  have h := hs s ht
  have hκ : e/(b+e*y s)*(b+e*y s) = e := div_mul_cancel₀ e h.1.1.ne'
  have hd := (((Scalar.on_segment (by norm_num) hy).2 s ht).const_mul e).const_add b
  obtain ⟨v,hv,ha,hn⟩ := polar_deriv (b := fun t => b+e*y t) (s := s) A.positive h.1 ht
    (uniqueDiffOn_Icc (by norm_num) _ ht) (fun t ht => (hs t ht).1) hd
  have hκ' : e/(b+e*y s)*level A.α (A.position b e y s) = e := by
    rw [position,(radius_spec A.positive s (Ioo_subset_Icc_self h.1)).2]
    exact hκ
  apply hv.congr_deriv
  rw [A.reconstruct h hκ ha hn,rate,mul_smul,← A.divided_eq hκ' he h.2.1]
  rfl

end
end SmalePugh.Proof.Lens.Frame
end

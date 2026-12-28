module

public import SmalePugh.Proof.LensData

/-!
# The angular height equation and its boundary values
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Lens
open Support Support.Lens Support.Flow
@[expose] public section

theorem speed_of_edge {s : ℝ} (h : k (ramp s) = 0) : speed s = 0 := by
  rcases le_or_gt s 0 with hs | hs
  · exact speed_left hs
  rcases le_or_gt 1 s with ht | ht
  · exact speed_right ht
  exact ((k_pos ⟨ramp_pos hs,ramp_lt ht⟩).ne' h).elim

theorem sweep_corner (α : ℝ) {s : ℝ} (h : k (edgeT s) = 0) : sweep α s = 0 := by
  have he : edgeT s = 0 ∨ edgeT s = 1 := by
    rcases mul_eq_zero.mp h with h | h
    · exact Or.inl h
    exact Or.inr (sub_eq_zero.mp h).symm
  rcases le_total s 1 with hs | hs
  · obtain ⟨ht,_,hw⟩ := edge_left (α := α) hs
    have h₁ : ramp s = 1 := by rcases he with he | he <;> linarith [(ramp_mem s).1]
    rw [hw,speed_of_edge (by rw [h₁,k_one]),mul_zero,zero_div]
  rcases le_total s 2 with hs' | hs'
  · obtain ⟨ht,_,hw⟩ := edge_top (α := α) ⟨hs,hs'⟩
    rw [ht] at h
    rw [hw,speed_of_edge h,mul_zero]
  obtain ⟨ht,_,hw⟩ := edge_right (α := α) hs'
  have h₁ : ramp (s-2) = 0 := by rcases he with he | he <;> linarith [(ramp_mem (s-2)).2]
  rw [hw,speed_of_edge (by rw [h₁,k_zero]),mul_zero,zero_div]

namespace Frame
variable (A : Frame)

def ratio (s b : ℝ) := (point A.α s b).2 / k (point A.α s b).1

def den (s b κ : ℝ) := A.denominator (point A.α s b) (A.ratio s b) κ

def drive (s b κ : ℝ) := radius A.α s b ^ 2 * sweep A.α s *
  A.numerator (point A.α s b) (A.ratio s b) κ / A.den s b κ

def safe (s b κ : ℝ) : Prop := b ∈ Ioo 0 (peak A.α) ∧ 1-κ*A.M ≠ 0 ∧ 0 < A.den s b κ

variable {b κ s q : ℝ} {x : Plane}

theorem denom_base (h : b ∈ Ico 0 (peak A.α)) (hb : b = 0 ∨ κ = 0)
    (he : (point A.α s b).2 = k (point A.α s b).1*q) :
    A.denominator (point A.α s b) q κ = D₀ A.α (point A.α s b).1 q := by
  let x := point A.α s b
  have h₀ : κ*x.2^A.α*(1-q) = 0 := by
    rcases hb with rfl | rfl
    · by_cases hz : x.2 = 0
      · rw [hz,Real.zero_rpow A.positive.ne',mul_zero,zero_mul]
      have hh : level A.α x = 0 := (radius_spec A.positive s (Ico_subset_Icc_self h)).2
      have hpos : 0 < x.2 := by
        unfold x at hz ⊢
        rw [point_zero A.positive] at hz ⊢
        exact (edge_bounds s).1.lt_of_ne (Ne.symm hz)
      have hk : k x.1 = x.2 := sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left
        (Real.rpow_pos_of_pos hpos _).ne')
      change x.2 = k x.1*q at he
      rw [hk] at he
      have hq : q = 1 := mul_left_cancel₀ hz (by rwa [mul_one,eq_comm])
      rw [hq,sub_self,mul_zero]
    · rw [zero_mul,zero_mul]
  rw [denominator,h₀,zero_mul,add_zero]

theorem denom_pos (h : b ∈ Ico 0 (peak A.α)) (hb : b = 0 ∨ κ = 0)
    (hq : q ∈ Icc (0:ℝ) 1) (he : (point A.α s b).2 = k (point A.α s b).1*q) :
    0 < A.denominator (point A.α s b) q κ := by
  rw [A.denom_base h hb he]
  exact D₀_pos A.positive hq (by rw [← he]; exact point_ne A.positive s h)

theorem drive_aux (h : b ∈ Ico 0 (peak A.α))
    (he : (point A.α s b).2 = k (point A.α s b).1*q) (κ : ℝ) :
    radius A.α s b ^ 2 * sweep A.α s * A.numerator (point A.α s b) q κ /
      A.denominator (point A.α s b) q κ = A.drive s b κ := by
  by_cases hk : k (point A.α s b).1 = 0
  · have hb : b = 0 := by
      rw [← (radius_spec A.positive s (Ico_subset_Icc_self h)).2,level,he,hk]
      simp
    rw [hb,point_zero A.positive] at hk
    have hz := sweep_corner A.α hk
    simp [drive,hz]
  · have hr : A.ratio s b = q := by rw [ratio,he,mul_div_cancel_left₀ _ hk]
    rw [drive,den,hr]

theorem invV_cont (x : Plane) (hκ : 1-κ*A.M ≠ 0) :
    ContinuousAt (Function.uncurry A.invV) (x,κ) := by
  unfold Function.uncurry invV
  split
  · exact continuousAt_snd.mul ((continuousAt_snd.comp continuousAt_fst).rpow_const
      (Or.inr A.positive.le))
  · exact continuousAt_snd.div (continuousAt_const.sub (continuousAt_snd.mul continuousAt_const)) hκ

theorem aux_cont (x : Plane) (q : ℝ) (hκ : 1-κ*A.M ≠ 0) :
    ContinuousAt (fun u : Plane × ℝ × ℝ => A.numerator u.1 u.2.1 u.2.2) (x,q,κ) ∧
    ContinuousAt (fun u : Plane × ℝ × ℝ => A.denominator u.1 u.2.1 u.2.2) (x,q,κ) := by
  have hv : ContinuousAt (fun u : Plane × ℝ × ℝ => A.invV u.1 u.2.2) (x,q,κ) :=
    (A.invV_cont x hκ).comp (x := (x,q,κ)) (f := fun u : Plane × ℝ × ℝ => (u.1,u.2.2))
      (continuousAt_fst.prodMk (continuousAt_snd.comp continuousAt_snd))
  have hp : ContinuousAt (fun u : Plane × ℝ × ℝ => u.1.2^A.α) (x,q,κ) :=
    (continuousAt_snd.comp continuousAt_fst).rpow_const (Or.inr A.positive.le)
  unfold numerator denominator R S D₀ reduced dk w k
  split <;> constructor <;> fun_prop

end Frame
end
end SmalePugh.Proof.Lens
end

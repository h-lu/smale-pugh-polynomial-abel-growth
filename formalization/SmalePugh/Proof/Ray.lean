module

public import SmalePugh.Proof.LensBoundary
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Radial coordinates in the lens

The normalized angular denominator remains positive at the two corners
for every possible limiting ratio z/k between zero and one.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Lens
open Support Support.Lens Support.Flow
@[expose] public section

def center (α : ℝ) : Plane := (1/2,starZ α)
def ray (α s r : ℝ) : Plane :=
  (1/2+r*(edgeT s-1/2),starZ α+r*(edgeZ s-starZ α))
def level (α : ℝ) (x : Plane) := x.2^α*(k x.1-x.2)

def inside (x : Plane) := x.1 ∈ Ioo (0:ℝ) 1 ∧ x.2 ∈ Ioo 0 (k x.1)

def D (α : ℝ) (x : Plane) :=
  (x.2-starZ α)*w α x + 2*(x.1-1/2)^2*x.2

def D₀ (α t q : ℝ) :=
  (1+α)/4*(q-4*starZ α)^2+(t-1/2)^2*q*((2+α)-(1+α)*q)

variable {α s r q t : ℝ} {x : Plane}

theorem D₀_pos (hα : 0 < α) (hq : q ∈ Icc (0:ℝ) 1)
    (hne : (t,k t*q) ≠ center α) : 0 < D₀ α t q := by
  have h : 0 < (2+α)-(1+α)*q := by nlinarith [hq.2]
  have h₁ := hq.1
  unfold D₀
  by_cases he : q = 4*starZ α
  · have ht : t ≠ 1/2 := by
      rintro rfl
      apply hne
      rw [he,k_mid,center]
      congr 1
      ring
    exact add_pos_of_nonneg_of_pos (by positivity)
      (mul_pos (mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ht))
        (he.symm ▸ mul_pos (by norm_num) (star_pos hα))) h)
  · have := sq_pos_of_ne_zero (sub_ne_zero.mpr he)
    positivity

theorem D₀_eq (hα : 0 < α) (t q : ℝ) :
    D₀ α t q = (k t*q-starZ α)*((1+α)*q-α)+2*(t-1/2)^2*q := by
  rw [D₀,k_square]
  linear_combination (4*starZ α-q) * star_eq hα

theorem D_eq (hα : 0 < α) (hx : x.2 = k x.1*q) :
    D α x = k x.1 * D₀ α x.1 q := by
  rw [D,w,D₀_eq hα,hx]
  ring

theorem inside.kpos (h : inside x) : 0 < k x.1 := k_pos h.1

theorem inside.ratio (h : inside x) : x.2/k x.1 ∈ Ioo (0:ℝ) 1 :=
  ⟨div_pos h.2.1 h.kpos,(div_lt_one h.kpos).mpr h.2.2⟩

theorem inside.eq_ratio (h : inside x) : x.2 = k x.1 * (x.2 / k x.1) :=
  (mul_div_cancel₀ _ h.kpos.ne').symm

theorem D_pos (hα : 0 < α) (hx : inside x) (hne : x ≠ center α) : 0 < D α x := by
  rw [D_eq hα hx.eq_ratio]
  exact mul_pos hx.kpos (D₀_pos hα (Ioo_subset_Icc_self hx.ratio)
    (by rw [← hx.eq_ratio]; exact hne))

@[fun_prop] theorem ray_C1 (α : ℝ) : ContDiff ℝ 1 (Function.uncurry (ray α)) := by
  unfold Function.uncurry ray
  fun_prop

@[fun_prop] theorem level_cont (hα : 0 ≤ α) : Continuous (level α) :=
  (continuous_snd.rpow_const (fun _ => Or.inr hα)).mul
    ((k_cont.comp continuous_fst).sub continuous_snd)

theorem ray_zero (α s : ℝ) : ray α s 0 = center α := by simp [ray,center]
theorem ray_one (α s : ℝ) : ray α s 1 = (edgeT s,edgeZ s) := by
  simp only [ray,one_mul,add_sub_cancel]

theorem level_center (α : ℝ) : level α (center α) = peak α := by simp only [level,center,peak,k_mid]

theorem level_edge (hα : 0 < α) (s : ℝ) : level α (ray α s 1) = 0 := by
  rw [ray_one,level]
  rcases (edge_mem s).2 with h | h <;> simp [h,Real.zero_rpow hα.ne']

theorem ray_ne (hα : 0 < α) (s : ℝ) (hr : r ≠ 0) : ray α s r ≠ center α := by
  intro h
  have h₁ : edgeT s = 1/2 := sub_eq_zero.mp ((mul_eq_zero.mp
    (show r*(edgeT s-1/2) = 0 by
      simpa [ray,center] using congrArg Prod.fst h)).resolve_left hr)
  have h₂ : edgeZ s = starZ α := sub_eq_zero.mp ((mul_eq_zero.mp
    (show r*(edgeZ s-starZ α) = 0 by
      simpa [ray,center] using congrArg Prod.snd h)).resolve_left hr)
  have he : ray α s 1 = center α := by rw [ray_one,h₁,h₂]; rfl
  exact (peak_pos hα).ne (by rw [← level_center,← he,level_edge hα])

theorem ray_gap (α s r : ℝ) :
    k (ray α s r).1 - (ray α s r).2 =
    (1-r)*(1/4-starZ α) + r*(k (edgeT s)-edgeZ s) +
      r*(1-r)*(edgeT s-1/2)^2 := by
  simp only [ray,k_square]
  ring

theorem inside_ray (hα : 0 < α) (s : ℝ) (hr : r ∈ Ico (0:ℝ) 1) :
    inside (ray α s r) := by
  have h₀ := hr.1
  have h₁ := sub_pos.mpr hr.2
  have hz : 0 < (ray α s r).2 := by
    change 0 < starZ α + r*(edgeZ s-starZ α)
    nlinarith [mul_pos h₁ (star_pos hα),mul_nonneg h₀ (edge_bounds s).1]
  have hk : (ray α s r).2 < k (ray α s r).1 := by
    apply sub_pos.mp
    rw [ray_gap]
    exact add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (mul_pos h₁ (sub_pos.mpr (star_lt hα)))
        (mul_nonneg h₀ (sub_nonneg.mpr (edge_bounds s).2))) (by positivity)
  refine ⟨?_,hz,hk⟩
  rcases mul_pos_iff.mp (show 0 < (ray α s r).1 * (1 - (ray α s r).1)
    from hz.trans hk) with h | h
  · exact ⟨h.1,sub_pos.mp h.2⟩
  · linarith [h.1,h.2]

end
end SmalePugh.Proof.Lens
end

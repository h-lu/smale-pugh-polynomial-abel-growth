module

public import SmalePugh.Proof.ClockTransport
public import SmalePugh.Proof.CompactExact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Reference shots in the middle and at the pole
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Match
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open scoped unitInterval ContDiff
open Polynomial


variable {a b k y h : ℝ} {x : ℝ → ℝ}

theorem edge_segment (ha : Edge a) : uIcc a 0 ⊆ PF.seg := by
  rcases ha with rfl|rfl
  · rw [uIcc_of_le (by norm_num)]
    exact Icc_subset_Icc_right zero_le_one
  · rw [uIcc_of_ge (by norm_num)]
    exact Icc_subset_Icc_left (by norm_num)

theorem base_den (k y t : ℝ) : den k base y t = -W.derivative.eval t/2 := by
  simp [den,Cub.eval_cubic,base,PF.W_rate]
  ring

theorem edge_W (ha : Edge a) : W.eval a = 0 := by
  rcases ha with rfl|rfl <;> norm_num [PF.W_eval]

theorem Clock.height (ha : Edge a) (hx : Clock a k ((base,h),a) x) :
    W.eval (x 1) = h^2 := by
  let f (s : ℝ) := W.eval (x s) - (h*s)^2
  have hf : f 0 = 0 := by simp [f,hx.origin,edge_W ha]
  have hd (s : ℝ) (hs : s ∈ I) : HasDerivWithinAt f ((0:ℝ)*f s) I s := by
    have hn : den k base (h*s) (x s) ≠ 0 := right_ne_zero_of_mul (hx.signed s hs).ne'
    have dh := (W.hasDerivAt (x s)).comp_hasDerivWithinAt s (hx.rate s hs)
    apply (dh.sub (((hasDerivAt_id' s).const_mul h).fun_pow 2).hasDerivWithinAt).congr_deriv
    dsimp only
    rw [base_den] at hn ⊢
    have hn' : W.derivative.eval (x s) ≠ 0 := by intro e; simp [e] at hn
    field_simp
    ring
  simpa [f,sub_eq_zero] using linear_end zero_le_one continuousOn_const hf hd

def model (k y t : ℝ) := k / Real.sqrt (y^2 + W.eval t)

theorem model_solves (hk : k^2 = 2) (he : y^2 + W.eval a = h^2) (hh : 0 < h)
    (hp : ∀ t ∈ uIcc a b, 0 < y^2 + W.eval t) :
    Solves (pair base) a b (k/h) (model k y) := by
  have hd (t : ℝ) (ht : t ∈ uIcc a b) :
      HasDerivAt (model k y) (velocity (pair base) t (model k y t)) t := by
    have hr := (Real.sqrt_pos.mpr (hp _ ht)).ne'
    apply ((hasDerivAt_const t k).div (((W.hasDerivAt t).const_add (y^2)).sqrt
      (hp _ ht).ne') hr).congr_deriv
    change _ = (cubic base.1).eval t * (model k y t)^3 + (cubic base.2).eval t * (model k y t)^2
    have hA : (cubic base.1).eval t = -W.derivative.eval t/4 := by
      simp [Cub.eval_cubic,base,PF.W_rate]; ring
    have hB : (cubic base.2).eval t = 0 := by simp [Cub.eval_cubic,base]
    simp only [hA,hB,zero_mul,add_zero]
    unfold model
    field_simp
    linear_combination 2 * W.derivative.eval t * k * hk
  exact ⟨by rw [model,he,Real.sqrt_sq hh.le],
    fun t ht => (hd t ht).continuousAt.continuousWithinAt,fun t ht => (hd t ht).hasDerivWithinAt⟩

theorem model_regular (ha : Edge a) (hk : k^2 = 2) (hy : 0 < y) :
    Solves (pair base) a 0 (k/y) (model k y) :=
  model_solves hk (by rw [edge_W ha,add_zero]) hy (fun _ ht =>
    add_pos_of_pos_of_nonneg (sq_pos_of_pos hy) (PF.W_bounds (edge_segment ha ht)).1)

theorem model_middle (ha : Edge a) (hk : k^2 = 2) (hh : 0 < h)
    (hx : Clock a k ((base,h),a) x) : Solves (pair base) (x 1) 0 (k/h) (model k 0) := by
  have h₀ : x (0/h) = a := by rw [zero_div]; exact hx.origin
  have hs := edge_segment ha (hx.maps ha hh le_rfl h₀
    (right_mem_Icc.mpr (by rw [zero_div]; exact zero_le_one)))
  have hmid : x 1 ∈ Ioo (-1:ℝ) 1 := by
    have h₁ := (hx.height ha).symm
    refine ⟨hs.1.lt_of_ne (fun e => ?_),hs.2.lt_of_ne (fun e => ?_)⟩
    · rw [← e,edge_W (Or.inl rfl)] at h₁; exact (sq_pos_of_pos hh).ne' h₁
    · rw [e,edge_W (Or.inr rfl)] at h₁; exact (sq_pos_of_pos hh).ne' h₁
  refine model_solves hk (by simp [hx.height ha]) hh ?_
  intro t ht
  simpa using PF.W_positive (ordConnected_Ioo.uIcc_subset hmid
    (show (0:ℝ) ∈ Ioo (-1:ℝ) 1 by norm_num) ht)

end
end SmalePugh.Proof.Match
end

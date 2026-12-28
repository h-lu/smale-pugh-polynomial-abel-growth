module

public import SmalePugh.Proof.Ramp

/-!
# The clockwise boundary path and its angular speed
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Lens
open Support Support.Lens Support.Flow
@[expose] public section

variable {s α : ℝ}

theorem star_pos (hα : 0 < α) : 0 < starZ α := by unfold starZ; positivity
theorem star_lt (hα : 0 < α) : starZ α < 1/4 := by
  rw [starZ,div_lt_iff₀ (by positivity)]
  linarith
theorem star_eq (hα : 0 < α) : (1+α)*starZ α = α/4 := by
  unfold starZ
  field_simp
theorem peak_pos (hα : 0 < α) : 0 < peak α :=
  mul_pos (Real.rpow_pos_of_pos (star_pos hα) _) (sub_pos.mpr (star_lt hα))

def edgeT (s : ℝ) := (1-ramp s)/2 + ramp (s-1) - ramp (s-2)/2
def edgeZ (s : ℝ) := k (ramp (s-1))
def edgeDT (s : ℝ) := -speed s/2 + speed (s-1) - speed (s-2)/2
def edgeDZ (s : ℝ) := dk (ramp (s-1))*speed (s-1)
def sweep (α s : ℝ) := (edgeZ s-starZ α)*edgeDT s - (edgeT s-1/2)*edgeDZ s

@[fun_prop] theorem edgeT_C1 : ContDiff ℝ 1 edgeT := by unfold edgeT; fun_prop
@[fun_prop] theorem edgeZ_C1 : ContDiff ℝ 1 edgeZ := by unfold edgeZ k; fun_prop

theorem edgeT_deriv (s : ℝ) : HasDerivAt edgeT (edgeDT s) s := by
  simpa only [Function.comp_apply,edgeT,edgeDT] using!
    ((((ramp_deriv s).const_sub 1).div_const 2).add
      ((ramp_deriv (s-1)).comp_sub_const s 1)).sub
        (((ramp_deriv (s-2)).comp_sub_const s 2).div_const 2)

theorem edgeZ_deriv (s : ℝ) : HasDerivAt edgeZ (edgeDZ s) s :=
  (k_deriv _).comp s ((ramp_deriv (s-1)).comp_sub_const s 1)

@[fun_prop] theorem sweep_cont (α : ℝ) : Continuous (sweep α) := by
  have h := ramp_C1.continuous
  unfold sweep edgeT edgeZ edgeDT edgeDZ dk k
  fun_prop

theorem edge_left (h : s ≤ 1) :
    edgeT s = (1-ramp s)/2 ∧ edgeZ s = 0 ∧ sweep α s = starZ α * speed s/2 := by
  simp only [sweep,edgeZ,edgeT,edgeDT,edgeDZ,ramp_left (show s-1 ≤ 0 by linarith),
    ramp_left (show s-2 ≤ 0 by linarith),speed_left (show s-1 ≤ 0 by linarith),
    speed_left (show s-2 ≤ 0 by linarith),k_zero]
  refine ⟨by ring,trivial,by ring⟩

theorem edge_top (h : s ∈ Icc (1:ℝ) 2) :
    edgeT s = ramp (s-1) ∧ edgeZ s = k (edgeT s) ∧
      sweep α s = (1/4-starZ α + (edgeT s-1/2)^2)*speed (s-1) := by
  have ht : edgeT s = ramp (s-1) := by
    simp [edgeT,ramp_right h.1,ramp_left (show s-2 ≤ 0 by linarith [h.2])]
  refine ⟨ht,by rw [ht]; rfl,?_⟩
  rw [sweep,edgeDT,edgeDZ,edgeZ,ht,speed_right h.1,
    speed_left (show s-2 ≤ 0 by linarith [h.2])]
  unfold k dk
  ring

theorem edge_right (h : 2 ≤ s) :
    edgeT s = 1-ramp (s-2)/2 ∧ edgeZ s = 0 ∧ sweep α s = starZ α * speed (s-2)/2 := by
  simp only [sweep,edgeZ,edgeT,edgeDT,edgeDZ,ramp_right (show 1 ≤ s by linarith),
    ramp_right (show 1 ≤ s-1 by linarith),speed_right (show 1 ≤ s by linarith),
    speed_right (show 1 ≤ s-1 by linarith),k_one]
  refine ⟨by ring,trivial,by ring⟩

theorem edge_mem (s : ℝ) :
    edgeT s ∈ Icc (0:ℝ) 1 ∧ (edgeZ s = 0 ∨ edgeZ s = k (edgeT s)) := by
  rcases le_total s 1 with h | h
  · obtain ⟨ht,hz,_⟩ := edge_left (α := 1) h
    rw [ht]
    obtain ⟨h₁,h₂⟩ := ramp_mem s
    exact ⟨⟨by linarith,by linarith⟩,Or.inl hz⟩
  rcases le_total s 2 with h' | h'
  · obtain ⟨ht,hz,_⟩ := edge_top (α := 1) ⟨h,h'⟩
    exact ⟨by rw [ht]; exact ramp_mem _,Or.inr hz⟩
  obtain ⟨ht,hz,_⟩ := edge_right (α := 1) h'
  rw [ht]
  obtain ⟨h₁,h₂⟩ := ramp_mem (s-2)
  exact ⟨⟨by linarith,by linarith⟩,Or.inl hz⟩

theorem edge_bounds (s : ℝ) : edgeZ s ∈ Icc 0 (k (edgeT s)) := by
  obtain ⟨ht,h⟩ := edge_mem s
  have hk := k_nonneg ht
  rcases h with h | h <;> rw [h] <;> exact ⟨by first | exact hk | exact le_rfl,
    by first | exact hk | exact le_rfl⟩

theorem sweep_nonneg (hα : 0 < α) (s : ℝ) : 0 ≤ sweep α s := by
  rcases le_total s 1 with h | h
  · rw [(edge_left h).2.2]
    exact div_nonneg (mul_nonneg (star_pos hα).le (speed_nonneg _)) two_pos.le
  rcases le_total s 2 with h' | h'
  · rw [(edge_top ⟨h,h'⟩).2.2]
    exact mul_nonneg (add_nonneg (sub_nonneg.mpr (star_lt hα).le) (sq_nonneg _)) (speed_nonneg _)
  rw [(edge_right h').2.2]
  exact div_nonneg (mul_nonneg (star_pos hα).le (speed_nonneg _)) two_pos.le

theorem sweep_pos (hα : 0 < α) (hs : s ∈ Icc (0:ℝ) 3)
    (hn : s ∉ ({0,1,2,3} : Set ℝ)) : 0 < sweep α s := by
  have h₀ : s ≠ 0 := fun h => hn (by simp [h])
  have h₁ : s ≠ 1 := fun h => hn (by simp [h])
  have h₂ : s ≠ 2 := fun h => hn (by simp [h])
  have h₃ : s ≠ 3 := fun h => hn (by simp [h])
  rcases lt_or_gt_of_ne h₁ with h | h
  · rw [(edge_left h.le).2.2]
    exact div_pos (mul_pos (star_pos hα) (speed_pos ⟨hs.1.lt_of_ne h₀.symm,h⟩)) two_pos
  rcases lt_or_gt_of_ne h₂ with h' | h'
  · rw [(edge_top ⟨h.le,h'.le⟩).2.2]
    exact mul_pos (add_pos_of_pos_of_nonneg (sub_pos.mpr (star_lt hα)) (sq_nonneg _))
      (speed_pos ⟨by linarith,by linarith⟩)
  rw [(edge_right h'.le).2.2]
  exact div_pos (mul_pos (star_pos hα)
    (speed_pos ⟨by linarith,by linarith [hs.2.lt_of_ne h₃]⟩)) two_pos

end
end SmalePugh.Proof.Lens
end

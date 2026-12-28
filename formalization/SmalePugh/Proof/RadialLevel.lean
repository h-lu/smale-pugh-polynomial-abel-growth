module

public import SmalePugh.Proof.Ray

/-!
# Inversion of the level along each ray
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Lens
open Support Support.Lens Support.Flow
@[expose] public section

variable {α s r c : ℝ}

theorem level_deriv {x : ℝ → Plane} {v : Plane} {K : Set ℝ}
    (h : HasDerivWithinAt x v K s) (hz : 0 < (x s).2) :
    HasDerivWithinAt (level α ∘ x)
      ((x s).2 ^ (α-1) * ((x s).2 * dk (x s).1 * v.1 - w α (x s)*v.2)) K s := by
  have ht : HasDerivWithinAt (fun u => (x u).1) v.1 K s :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s h
  have hy : HasDerivWithinAt (fun u => (x u).2) v.2 K s :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s h
  apply ((hy.rpow_const (p := α) (Or.inl hz.ne')).mul
    (((k_deriv _).comp_hasDerivWithinAt _ ht).sub hy)).congr_deriv
  simp only [Pi.sub_apply,Function.comp_apply,w,Real.rpow_sub hz,Real.rpow_one]
  field_simp
  ring

theorem ray_deriv (α s r : ℝ) : HasDerivAt (ray α s)
    (edgeT s-1/2,edgeZ s-starZ α) r := by
  have du := hasDerivAt_id' r
  simpa only [one_mul,ray] using! ((du.mul_const (edgeT s-1/2)).const_add (1/2)).prodMk
    ((du.mul_const (edgeZ s-starZ α)).const_add (starZ α))

theorem radial_deriv (hα : 0 < α) (s : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (level α ∘ ray α s)
      (-((ray α s r).2^(α-1))*D α (ray α s r)/r) r := by
  have h := (inside_ray hα s (Ioo_subset_Ico_self hr)).2.1
  apply ((level_deriv (α := α) ((ray_deriv α s r).hasDerivWithinAt (s := univ)) h).hasDerivAt
    univ_mem).congr_deriv
  have hn := hr.1.ne'
  rw [eq_div_iff hn]
  unfold D dk
  simp only [ray]
  ring

theorem radial_cont (hα : 0 < α) (s : ℝ) : Continuous (level α ∘ ray α s) :=
  (level_cont hα.le).comp (continuous_iff_continuousAt.mpr fun _ =>
    (ray_deriv _ _ _).continuousAt)

theorem radial_decreasing (hα : 0 < α) (s : ℝ) :
    StrictAntiOn (level α ∘ ray α s) (Icc 0 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (radial_cont hα s).continuousOn
  rw [interior_Icc]
  intro r hr
  rw [(radial_deriv hα s hr).deriv]
  have hx := inside_ray hα s (Ioo_subset_Ico_self hr)
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
    (neg_neg_of_pos (Real.rpow_pos_of_pos hx.2.1 _))
    (D_pos hα hx (ray_ne hα _ hr.1.ne'))) hr.1

theorem radial_surjective (hα : 0 < α) (s : ℝ) (hc : c ∈ Icc 0 (peak α)) :
    ∃ r ∈ Icc (0:ℝ) 1, level α (ray α s r) = c := by
  apply intermediate_value_Icc' zero_le_one (radial_cont hα s).continuousOn
  simpa only [Function.comp_apply,level_edge hα,ray_zero,level_center] using hc

def radius (α s c : ℝ) := Function.invFunOn (level α ∘ ray α s) (Icc 0 1) c
def point (α s c : ℝ) := ray α s (radius α s c)

theorem radius_spec (hα : 0 < α) (s : ℝ) (hc : c ∈ Icc 0 (peak α)) :
    radius α s c ∈ Icc (0:ℝ) 1 ∧ level α (point α s c) = c :=
  Function.invFunOn_pos (f := level α ∘ ray α s) (radial_surjective hα s hc)

theorem radius_unique (hα : 0 < α) {s c r : ℝ} (hr : r ∈ Icc (0:ℝ) 1)
    (he : level α (ray α s r) = c) : radius α s c = r := by
  subst c
  exact (radial_decreasing hα _).injOn.leftInvOn_invFunOn hr

theorem radius_zero (hα : 0 < α) (s : ℝ) : radius α s 0 = 1 :=
  radius_unique hα (right_mem_Icc.mpr zero_le_one) (level_edge hα _)

theorem point_zero (hα : 0 < α) (s : ℝ) : point α s 0 = (edgeT s,edgeZ s) := by
  rw [point,radius_zero hα,ray_one]

theorem radius_pos (hα : 0 < α) (s : ℝ) (hc : c ∈ Ico 0 (peak α)) :
    0 < radius α s c := by
  obtain ⟨hr,he⟩ := radius_spec hα s (Ico_subset_Icc_self hc)
  refine hr.1.lt_of_ne fun hn => hc.2.ne ?_
  rw [← he,point,← hn,ray_zero,level_center]

theorem radius_mem (hα : 0 < α) (s : ℝ) (hc : c ∈ Ioo 0 (peak α)) :
    radius α s c ∈ Ioo (0:ℝ) 1 := by
  obtain ⟨hr,he⟩ := radius_spec hα s (Ioo_subset_Icc_self hc)
  refine ⟨radius_pos hα s (Ioo_subset_Ico_self hc),hr.2.lt_of_ne fun hn => hc.1.ne' ?_⟩
  rw [← he,point,hn,level_edge hα]

theorem point_inside (hα : 0 < α) (s : ℝ) (hc : c ∈ Ioo 0 (peak α)) :
    inside (point α s c) :=
  inside_ray hα s (Ioo_subset_Ico_self (radius_mem hα s hc))

theorem point_ne (hα : 0 < α) (s : ℝ) (hc : c ∈ Ico 0 (peak α)) :
    point α s c ≠ center α := ray_ne hα s (radius_pos hα s hc).ne'

end
end SmalePugh.Proof.Lens
end

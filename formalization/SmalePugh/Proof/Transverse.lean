module

public import SmalePugh.Proof.Plane
import Mathlib.Tactic.Linarith

/-!
# Nearby whole orbits meet a prescribed short transverse segment

Every point of the given orbit has a neighborhood whose bounded trajectories
cross the segment. A common ambient bound suffices for the Grönwall estimate.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal
namespace SmalePugh.Proof
open Support Support.Planar Support.Flow
public section

theorem small_interval {s : Set ℝ} {x : ℝ} (h : s ∈ 𝓝 x) :
    ∃ a b, a < x ∧ x < b ∧ Icc a b ⊆ s := by
  obtain ⟨d,hd,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  rw [Real.closedBall_eq_Icc] at hs
  exact ⟨_,_,sub_lt_self _ hd,lt_add_of_pos_right _ hd,hs⟩

theorem stable_crossing {x : ℝ → Plane} {s : ℝ} {v : Plane}
    (hd : HasDerivAt x v s) (hv : v.1 ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ a b δ : ℝ, a < b ∧ 0 < δ ∧ ∀ y : ℝ → Plane, Continuous y →
      (∀ t ∈ Icc a b, dist (y t) (x t) < δ) →
      (range y ∩ ({(x s).1} ×ˢ Metric.closedBall (x s).2 ε)).Nonempty := by
  let L : Plane → ℝ := fun u => v.1 * (u.1 - (x s).1)
  have hL : Continuous L := continuous_const.mul (continuous_fst.sub continuous_const)
  have hf : HasDerivAt (fun t => (x t).1) v.1 s :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hd
  have h : HasDerivAt (L ∘ x) (v.1 * v.1) s :=
    (hf.sub_const (x s).1).const_mul v.1
  have hp := eventually_nhdsWithin_iff.mp
    (h.tendsto_slope.eventually (lt_mem_nhds (mul_self_pos.mpr hv)))
  have he := hd.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ (half_pos hε))
  obtain ⟨a,b,ha,hb,hI⟩ := small_interval (inter_mem hp he)
  have hab := ha.trans hb
  have h'a : L (x a) < 0 := by
    have h₁ := (hI (left_mem_Icc.mpr hab.le)).1 (show a ≠ s from ha.ne)
    have hz : (L ∘ x) s = 0 := by simp [L]
    change 0 < slope (L ∘ x) s a at h₁
    rw [slope_def_field,hz,sub_zero,div_pos_iff] at h₁
    exact (h₁.resolve_left (fun h => (sub_neg.mpr ha).not_ge h.2.le)).1
  have h'b : 0 < L (x b) := by
    have h₁ := (hI (right_mem_Icc.mpr hab.le)).1 (show b ≠ s from hb.ne')
    have hz : (L ∘ x) s = 0 := by simp [L]
    change 0 < slope (L ∘ x) s b at h₁
    rw [slope_def_field,hz,sub_zero,div_pos_iff] at h₁
    exact (h₁.resolve_right (fun h => (sub_pos.mpr hb).not_ge h.2.le)).1
  obtain ⟨l,hl,hleft⟩ := Metric.mem_nhds_iff.mp
    (hL.continuousAt.preimage_mem_nhds (gt_mem_nhds h'a))
  obtain ⟨r,hr,hright⟩ := Metric.mem_nhds_iff.mp
    (hL.continuousAt.preimage_mem_nhds (lt_mem_nhds h'b))
  refine ⟨a,b,min (ε/2) (min l r),hab,lt_min (half_pos hε) (lt_min hl hr),?_⟩
  intro y hy hclose
  have la : L (y a) < 0 := hleft (Metric.mem_ball.mpr
    ((hclose a (left_mem_Icc.mpr hab.le)).trans_le ((min_le_right _ _).trans (min_le_left _ _))))
  have rb : 0 < L (y b) := hright (Metric.mem_ball.mpr
    ((hclose b (right_mem_Icc.mpr hab.le)).trans_le ((min_le_right _ _).trans (min_le_right _ _))))
  obtain ⟨t,ht,ht₀⟩ := intermediate_value_Icc hab.le (hL.comp hy).continuousOn
    (show (0 : ℝ) ∈ Icc ((L ∘ y) a) ((L ∘ y) b) from ⟨la.le,rb.le⟩)
  refine ⟨y t,mem_range_self _,sub_eq_zero.mp ((mul_eq_zero.mp ht₀).resolve_left hv),?_⟩
  have h₁ := (hclose t ht).trans_le (min_le_left _ _)
  have h₂ : dist (x t) (x s) < ε/2 := (hI ht).2
  have h₃ := (dist_triangle (y t) (x t) (x s)).trans (add_le_add h₁.le h₂.le)
  rw [add_halves,Prod.dist_eq] at h₃
  exact (max_le_iff.mp h₃).2

variable {f g : BiPoly} {C : Set Plane} {u : Plane}

theorem orbit_crossing (hc : Orbit f g C) (hu : u ∈ C) (hv : (field f g u).1 ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ U, IsOpen U ∧ C ⊆ U ∧ ∀ D, Orbit f g D → D ⊆ U →
      (D ∩ ({u.1} ×ˢ Metric.closedBall u.2 ε)).Nonempty := by
  obtain ⟨R,hR⟩ := (compact_orbit hc).isBounded.subset_closedBall 0
  let W := Metric.closedBall (0 : Plane) (R+1)
  have hW : C ⊆ Metric.ball 0 (R+1) :=
    hR.trans (Metric.closedBall_subset_ball (lt_add_of_pos_right _ one_pos))
  obtain ⟨L,hL⟩ := field_lipschitz f g 1 (isCompact_closedBall (0 : Plane) (R+1))
  let K := {u.1} ×ˢ Metric.closedBall u.2 ε
  let S := {p | ∀ D, Orbit f g D → D ⊆ W → p ∈ D → (D ∩ K).Nonempty}
  refine ⟨Metric.ball 0 (R+1) ∩ interior S, Metric.isOpen_ball.inter isOpen_interior,
    subset_inter hW ?_,?_⟩
  · obtain ⟨x,dx,⟨T,hT,hp⟩,_,rfl⟩ := hc
    obtain ⟨s,rfl⟩ := hu
    obtain ⟨a,b,δ,hab,hδ,hcross⟩ := stable_crossing (dx s) hv hε
    have hx : Continuous x := continuous_iff_continuousAt.mpr fun t => (dx t).continuousAt
    intro p hpc
    rw [← hp.image_Icc hT (a-T)] at hpc
    obtain ⟨c,hc,rfl⟩ := hpc
    have hca : c ≤ a := by simpa using hc.2
    rw [mem_interior_iff_mem_nhds]
    refine Metric.mem_nhds_iff.mpr ⟨δ / Real.exp (L * (b-c)), div_pos hδ (Real.exp_pos _),?_⟩
    intro q hq D hd hD hqd
    obtain ⟨y,hyc,hyD,dy⟩ := orbit_param hd hqd c (σ := 1) (by simp [signs])
    have hy : Continuous y := continuous_iff_continuousAt.mpr fun t => (dy t).continuousAt
    have hbnd := dist_le_of_trajectories_ODE_of_mem
      (v := fun _ z => (1:ℝ) • field f g z) (s := fun _ => W) (b := b) (fun _ _ => hL)
      hy.continuousOn (fun t _ => (dy t).hasDerivWithinAt)
      (fun t _ => hD (hyD ▸ mem_range_self t)) hx.continuousOn
      (fun t _ => by simpa only [one_smul] using (dx t).hasDerivWithinAt)
      (fun t _ => Metric.ball_subset_closedBall (hW (mem_range_self t)))
      (show dist (y c) (x c) ≤ dist q (x c) by rw [hyc])
    rw [← hyD]
    apply hcross y hy
    intro t ht
    exact (hbnd t ⟨hca.trans ht.1,ht.2⟩).trans_lt
      ((mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 c) L.coe_nonneg))
        dist_nonneg).trans_lt ((lt_div_iff₀ (Real.exp_pos _)).mp (Metric.mem_ball.mp hq)))
  · intro D hd hD
    have hn : D.Nonempty := by obtain ⟨z,_,_,_,rfl⟩ := hd; exact range_nonempty z
    obtain ⟨p,hp⟩ := hn
    exact interior_subset (s := S) (hD hp).2 D hd
      (fun _ ht => Metric.ball_subset_closedBall (hD ht).1) hp

end
end SmalePugh.Proof
end

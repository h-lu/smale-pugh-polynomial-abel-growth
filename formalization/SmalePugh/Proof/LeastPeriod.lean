module

public import SmalePugh.Proof.PlanarTubes
import Mathlib.Tactic.Linarith

/-!
# Regular periodic images and their first positive traversal
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof
open Support Support.Flow
public section

variable {f g : BiPoly} {z : ℝ → Plane}

theorem entire_segment (h : ∀ t, HasDerivAt z (field f g (z t)) t) (a b : ℝ) :
    Follows (fun _ => oriented f g 1) a b (z a) z := by
  exact ⟨rfl,fun t _ => (h t).continuousAt.continuousWithinAt,
    fun t _ => by simpa [oriented] using (h t).hasDerivWithinAt (s := uIcc a b)⟩

theorem period_of_meeting (h : ∀ t, HasDerivAt z (field f g (z t)) t)
    {s t : ℝ} (he : z s = z t) : Function.Periodic z (t-s) := by
  let y := fun u => z (u+(t-s))
  have hy : ∀ u, HasDerivAt y (field f g (y u)) u :=
    fun u => (h _).comp_add_const u (t-s)
  intro u
  have hx := entire_segment hy s u
  rw [show y s = z s from by simpa [y] using he.symm] at hx
  exact plane_unique hx (entire_segment h s u) right_mem_uIcc

theorem periodicImages : PeriodicImages := by
  intro f g z h hp hn
  have hc : Continuous z := continuous_iff_continuousAt.mpr fun t => (h t).continuousAt
  obtain ⟨T,hT,hp⟩ := hp
  have hr (t) : field f g (z t) ≠ 0 := by
    intro he
    have hz (u) : z u = z t := by
      apply plane_unique (entire_segment h t u) (y := fun _ => z t) _ right_mem_uIcc
      exact ⟨rfl,continuousOn_const,fun _ _ => by
        simp only [oriented,he,smul_zero]; exact hasDerivWithinAt_const _ _ _⟩
    obtain ⟨s,u,hs⟩ := hn
    exact hs ((hz s).trans (hz u).symm)
  refine ⟨?_,hr,hp.compact_of_continuous hT.ne' hc,?_⟩
  · intro t _
    have hh := planar_chart f g 1 0
    have hs : ∀ u, Segment.endValue (fun _ _ => oriented f g 1) id 0 (z 0,u) = z u :=
      fun u => evolve_eq (entire_segment h 0 u) right_mem_uIcc
    have ha := (Segment.analytic hh (z := (z 0,t)) ⟨z,entire_segment h 0 t⟩).2
    exact (ha.comp ((analyticAt_const (v := z 0)).prod analyticAt_id)).congr
      (Eventually.of_forall hs)
  obtain ⟨ε,hε,hbound⟩ := Metric.mem_nhdsWithin_iff.mp
    ((h 0).eventually_ne (c := z 0) (hr 0))
  let S := Ici ε ∩ {s | z s = z 0}
  have hs {s : ℝ} (hpos : 0 < s) (hper : Function.Periodic z s) : s ∈ S := by
    have he : z s = z 0 := by simpa using hper 0
    refine ⟨le_of_not_gt fun hlt => ?_,he⟩
    exact hbound (show s ∈ Metric.ball 0 ε ∩ {0}ᶜ from
      ⟨by simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos hpos],hpos.ne'⟩) he
  have hcl : IsClosed S := isClosed_Ici.inter (isClosed_eq hc continuous_const)
  have hb : BddBelow S := ⟨ε,fun _ hs' => hs'.1⟩
  let τ := sInf S
  have hm : τ ∈ S := hcl.csInf_mem ⟨T,hs hT hp⟩ hb
  have ht : 0 < τ := hε.trans_le hm.1
  have hτ : Function.Periodic z τ := by
    simpa using period_of_meeting h (show z 0 = z τ from Eq.symm hm.2)
  have hmin (s) (hpos : 0 < s) (hper : Function.Periodic z s) := csInf_le hb (hs hpos hper)
  refine ⟨τ,ht,hτ,hmin,fun a => ⟨?_,?_⟩⟩
  · intro s hs' t ht' he
    rcases lt_trichotomy s t with hst | hst | hst
    · have : τ ≤ t-s := hmin _ (sub_pos.mpr hst) (period_of_meeting h he)
      linarith [ht'.2,hs'.1]
    · exact hst
    · have : τ ≤ s-t := hmin _ (sub_pos.mpr hst) (period_of_meeting h he.symm)
      linarith [hs'.2,ht'.1]
  · refine Subset.antisymm (image_subset_range _ _) ?_
    rintro _ ⟨t,rfl⟩
    exact ⟨_,toIcoMod_mem_Ico ht a t,(hτ.zsmul (toIcoDiv ht a t)).sub_eq t⟩

end
end SmalePugh.Proof
end

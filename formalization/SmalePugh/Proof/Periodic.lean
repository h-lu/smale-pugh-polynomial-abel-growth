module

public import SmalePugh.Support.Planar
public import SmalePugh.Support.Flows
public import Mathlib.Algebra.Field.Periodic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic.Linarith

/-!
# Periodic continuation of a closed autonomous flight

At the seam the two one-sided derivatives coincide since both endpoints
have the same velocity. Reversing the orientation does not change the image.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof
open Support Support.Planar Support.Flow
public section

theorem periodic_extension {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {x : ℝ → E} {T : ℝ} (hT : 0 < T) (he : x T = x 0)
    (hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt x (F (x t)) (Icc 0 T) t) :
    ∃ z : ℝ → E, (∀ t, HasDerivAt z (F (z t)) t) ∧ Function.Periodic z T ∧
      EqOn z x (Icc 0 T) ∧ range z = x '' Ico 0 T := by
  let z := x ∘ toIcoMod hT 0
  have hp : Function.Periodic z T := (toIcoMod_periodic hT 0).comp x
  have heq : EqOn z x (Icc 0 T) := by
    intro t ht
    rcases ht.2.eq_or_lt with rfl | h
    · simpa [z,toIcoMod_apply_left,he] using hp 0
    · exact congrArg x ((toIcoMod_eq_self hT).mpr ⟨ht.1, by simpa⟩)
  have hz (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivWithinAt z (F (z t)) (Icc 0 T) t := by
    rw [heq ht]
    exact (hd t ht).congr heq (heq ht)
  have hzero : HasDerivAt z (F (z 0)) 0 := by
    have hR := hz 0 (left_mem_Icc.mpr hT.le)
    have hL : HasDerivWithinAt z (F (z 0)) (Icc (-T) 0) 0 := by
      have hm : MapsTo (fun t => t + T) (Icc (-T) 0) (Icc 0 T) := by
        intro t ht
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have h := (hz (0+T) (hm (right_mem_Icc.mpr (neg_nonpos.mpr hT.le)))).scomp
        (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).add_const T).hasDerivWithinAt hm
      rw [one_smul, hp 0] at h
      exact h.congr (fun t _ => (hp t).symm) (hp 0).symm
    apply (hL.union hR).hasDerivAt
    rw [Icc_union_Icc_eq_Icc (neg_nonpos.mpr hT.le) hT.le]
    exact Icc_mem_nhds (neg_neg_of_pos hT) hT
  have hi (t : ℝ) (ht : t ∈ Ico 0 T) : HasDerivAt z (F (z t)) t := by
    rcases ht.1.eq_or_lt with h | h
    · rwa [← h]
    · exact (hz t (Ico_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds h ht.2)
  refine ⟨z, ?_, hp, heq, ?_⟩
  · intro t
    let d := toIcoDiv hT 0 t • T
    have hpd : Function.Periodic z d := hp.zsmul _
    have h := (hi (t-d) (toIcoMod_mem_Ico' hT t)).comp_sub_const t d
    rw [hpd.sub_eq t] at h
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun s => (hpd.sub_eq s).symm)
  · apply Subset.antisymm
    · rintro _ ⟨t,rfl⟩
      exact ⟨_,toIcoMod_mem_Ico' hT t,rfl⟩
    · rintro _ ⟨t,ht,rfl⟩
      exact ⟨t,heq (Ico_subset_Icc_self ht)⟩

theorem compact_orbit {f g : BiPoly} {C : Set Plane} (h : Orbit f g C) : IsCompact C := by
  obtain ⟨z,hz,⟨T,hT,hp⟩,_,rfl⟩ := h
  exact hp.compact_of_continuous hT.ne'
    (continuous_iff_continuousAt.mpr fun t => (hz t).continuousAt)

theorem oriented_orbit {f g : BiPoly} {σ : ℝ} (hσ : σ ∈ signs)
    {z : ℝ → Plane} {T : ℝ} (hT : 0 < T) (hp : Function.Periodic z T)
    (hd : ∀ t, HasDerivAt z (σ • field f g (z t)) t)
    (hn : ∃ s t, z s ≠ z t) : Orbit f g (range z) := by
  rcases hσ with h | h
  · change σ = 1 at h
    subst σ
    exact ⟨z, by simpa using hd, ⟨T,hT,hp⟩,hn,rfl⟩
  · change σ = -1 at h
    subst σ
    refine ⟨fun s => z (-s), ?_, ⟨T,hT,?_⟩,?_,?_⟩
    · intro s
      simpa [Function.comp_def] using (hd (-s)).scomp s (hasDerivAt_id' s).neg
    · intro t
      change z (-(t + T)) = z (-t)
      rw [show -(t+T) = -t-T by ring,hp.sub_eq]
    · obtain ⟨s,t,hst⟩ := hn
      exact ⟨-s,-t,by simpa using hst⟩
    · ext u
      exact ⟨fun ⟨s,hs⟩ => ⟨-s,hs⟩,fun ⟨s,hs⟩ => ⟨-s,by simpa using hs⟩⟩

theorem closed_flight {f g : BiPoly} {σ : ℝ} {sect : Set Plane} {u : Plane}
    (hσ : σ ∈ signs) (h : Flight f g σ sect u u) :
    ∃ C, Orbit f g C ∧ C ∩ sect = {u} := by
  obtain ⟨hu,_,_,_,T,hT,x,hx,he,hn⟩ := h
  obtain ⟨z,hz,hp,heq,hr⟩ := periodic_extension (F := fun v => σ • field f g v)
    hT (he.trans hx.1.symm) (by rw [← uIcc_of_le hT.le]; exact hx.2.2)
  have hz0 : z 0 = u := (heq (left_mem_Icc.mpr hT.le)).trans hx.1
  have hne : ∃ s t, z s ≠ z t := by
    obtain ⟨t,ht₁,ht₂⟩ := exists_between hT
    refine ⟨t,0,?_⟩
    rw [hz0, heq ⟨ht₁.le, ht₂.le⟩]
    exact fun h => hn t ⟨ht₁,ht₂⟩ (h.symm ▸ hu)
  refine ⟨_,oriented_orbit hσ hT hp hz hne, Subset.antisymm ?_
    (singleton_subset_iff.mpr ⟨⟨0,hz0⟩,hu⟩)⟩
  rw [hr]
  rintro _ ⟨⟨t,ht,rfl⟩,hs⟩
  rcases ht.1.eq_or_lt with e | e
  · subst t; exact hx.1
  · exact (hn t ⟨e,ht.2⟩ hs).elim

end
end SmalePugh.Proof
end

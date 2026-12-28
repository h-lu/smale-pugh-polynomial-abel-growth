module

public import SmalePugh.Proof.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Tactic.FinCases

/-!
# Polynomial vector fields and whole orbits

Uniqueness is needed at either end of a first flight. All Lipschitz
constants used below are local to compact sets of actual trajectories.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal ContDiff
namespace SmalePugh.Proof
open Support Support.Planar Support.Flow
public section

theorem polynomial_smooth (f : BiPoly) :
    ContDiff ℝ ω (fun z : Plane => MvPolynomial.eval ![z.1,z.2] f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval_C]; exact contDiff_const
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    apply hp.mul
    fin_cases i
    · exact contDiff_fst
    · exact contDiff_snd

theorem field_smooth (f g : BiPoly) : ContDiff ℝ ω (field f g) :=
  (polynomial_smooth f).prodMk (polynomial_smooth g)

variable {f g : BiPoly} {σ : ℝ} {C D sect : Set Plane} {u v : Plane}

theorem field_lipschitz (f g : BiPoly) (σ : ℝ) {K : Set Plane} (hK : IsCompact K) :
    ∃ L : ℝ≥0, LipschitzOnWith L (fun x => σ • field f g x) K := by
  obtain ⟨r,hr⟩ := hK.isBounded.subset_closedBall 0
  have h : ContDiff ℝ ω (fun x => σ • field f g x) :=
    (contDiff_const (c := σ)).smul (field_smooth f g)
  obtain ⟨L,hL⟩ := h.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall (0 : Plane) r) (isCompact_closedBall _ _)
  exact ⟨L,hL.mono hr⟩

theorem orbit_param (hc : Orbit f g C) (hu : u ∈ C) (s : ℝ) (hσ : σ ∈ signs) :
    ∃ z : ℝ → Plane, z s = u ∧ range z = C ∧ ∀ t, HasDerivAt z (σ • field f g (z t)) t := by
  obtain ⟨x,hx,_,_,rfl⟩ := hc
  obtain ⟨t,rfl⟩ := hu
  have hsq : σ * σ = 1 := by
    rcases hσ with h | h <;> change σ = _ at h <;> rw [h] <;> ring
  let τ : ℝ → ℝ := fun y => t + σ * (y - s)
  have hτ : Function.Surjective τ := by
    intro b
    exact ⟨s+σ*(b-t),by simp [τ, ← mul_assoc, hsq]⟩
  refine ⟨x ∘ τ, by simp [τ], hτ.range_comp x, fun y => ?_⟩
  have hd : HasDerivAt τ σ y := by
    simpa [τ] using ((((hasDerivAt_id' y).sub_const s).const_mul σ).const_add t)
  exact (hx _).scomp y hd

theorem orbit_eq (hc : Orbit f g C) (hd : Orbit f g D) (hu : u ∈ C) (hv : u ∈ D) :
    C = D := by
  obtain ⟨x,hx,ex,dx⟩ := orbit_param hc hu 0 (σ := 1) (by simp [signs])
  obtain ⟨y,hy,ey,dy⟩ := orbit_param hd hv 0 (σ := 1) (by simp [signs])
  obtain ⟨L,hL⟩ := field_lipschitz f g 1 ((compact_orbit hc).union (compact_orbit hd))
  have he : x = y := ODE_solution_unique_univ
    (v := fun _ z => (1:ℝ) • field f g z) (s := fun _ => C ∪ D) (fun _ => hL)
    (fun t => ⟨dx t,Or.inl (ex ▸ mem_range_self t)⟩)
    (fun t => ⟨dy t,Or.inr (ey ▸ mem_range_self t)⟩) (hx.trans hy.symm)
  rw [← ex, ← ey, he]

theorem plane_agree {a b : ℝ} {x y : ℝ → Plane}
    (hx : ContinuousOn x (Icc a b)) (hy : ContinuousOn y (Icc a b))
    (dx : ∀ t ∈ Icc a b, HasDerivWithinAt x (σ • field f g (x t)) (Icc a b) t)
    (dy : ∀ t ∈ Icc a b, HasDerivWithinAt y (σ • field f g (y t)) (Icc a b) t)
    (he : x a = y a ∨ x b = y b) : EqOn x y (Icc a b) := by
  let K := x '' Icc a b ∪ y '' Icc a b
  have hK : IsCompact K := (isCompact_Icc.image_of_continuousOn hx).union
    (isCompact_Icc.image_of_continuousOn hy)
  obtain ⟨L,hL⟩ := field_lipschitz f g σ hK
  have hxK (t : ℝ) (ht : t ∈ Icc a b) : x t ∈ K := Or.inl (mem_image_of_mem _ ht)
  have hyK (t : ℝ) (ht : t ∈ Icc a b) : y t ∈ K := Or.inr (mem_image_of_mem _ ht)
  rcases he with he | he
  · have h (t : ℝ) (ht : t ∈ Ico a b) : Icc a b ∈ 𝓝[≥] t :=
      mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1)
    exact ODE_solution_unique_of_mem_Icc_right
      (v := fun _ z => σ • field f g z) (s := fun _ => K) (fun _ _ => hL)
      hx (fun t ht => (dx t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (h t ht))
      (fun t ht => hxK t (Ico_subset_Icc_self ht))
      hy (fun t ht => (dy t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (h t ht))
      (fun t ht => hyK t (Ico_subset_Icc_self ht)) he
  · have h (t : ℝ) (ht : t ∈ Ioc a b) : Icc a b ∈ 𝓝[≤] t :=
      mem_of_superset (Icc_mem_nhdsLE ht.1) (Icc_subset_Icc_right ht.2)
    exact ODE_solution_unique_of_mem_Icc_left
      (v := fun _ z => σ • field f g z) (s := fun _ => K) (fun _ _ => hL)
      hx (fun t ht => (dx t (Ioc_subset_Icc_self ht)).mono_of_mem_nhdsWithin (h t ht))
      (fun t ht => hxK t (Ioc_subset_Icc_self ht))
      hy (fun t ht => (dy t (Ioc_subset_Icc_self ht)).mono_of_mem_nhdsWithin (h t ht))
      (fun t ht => hyK t (Ioc_subset_Icc_self ht)) he

/-- For an entire orbit, membership at the two ends of a flight is equivalent. -/
theorem flight_iff (hc : Orbit f g C) (hσ : σ ∈ signs) (h : Flight f g σ sect u v) :
    u ∈ C ↔ v ∈ C := by
  obtain ⟨_,_,_,_,T,hT,x,hx,he,_⟩ := h
  unfold Follows at hx
  rw [uIcc_of_le hT.le] at hx
  have aux (s : ℝ) (hs : s = 0 ∨ s = T) (hmem : x s ∈ C) : x 0 ∈ C ∧ x T ∈ C := by
    obtain ⟨z,hsz,hz,hd⟩ := orbit_param hc hmem s hσ
    have hzx := plane_agree
      (continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt).continuousOn hx.2.1
      (fun t _ => (hd t).hasDerivWithinAt) hx.2.2
      (show z 0 = x 0 ∨ z T = x T from by rcases hs with rfl | rfl <;> simp [hsz])
    rw [← hzx (left_mem_Icc.mpr hT.le),← hzx (right_mem_Icc.mpr hT.le),← hz]
    exact ⟨mem_range_self _,mem_range_self _⟩
  rw [← hx.1,← he]
  exact ⟨fun h0 => (aux 0 (Or.inl rfl) h0).2, fun ht => (aux T (Or.inr rfl) ht).1⟩

end
end SmalePugh.Proof
end

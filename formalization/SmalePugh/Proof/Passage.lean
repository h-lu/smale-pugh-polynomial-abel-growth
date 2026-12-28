module

public import SmalePugh.Proof.PlanarTubes
public import SmalePugh.Proof.Circuits
import Mathlib.Tactic.Linarith

/-!
# A transverse first passage and its inverse

Avoidance of the closed section in the interior of a given passage will
allow neighboring flights to be identified as first passages as well.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof
open Support Support.Planar Support.Flow
@[expose] public section

def Passage (f g : BiPoly) (σ : ℝ) (S : Set Plane) (u v : Plane) : Prop :=
  u ∈ S ∧ v ∈ S ∧ Flight f g σ (closure S) u v

variable {f g : BiPoly} {σ : ℝ} {S : Set Plane} {u v w : Plane}

theorem Passage.flight (h : Passage f g σ S u v) : Flight f g σ S u v := by
  obtain ⟨hu,hv,_,_,a,b,T,hT,x,hx,hv',hh⟩ := h
  exact ⟨hu,hv,a,b,T,hT,x,hx,hv',fun t ht hs => hh t ht (subset_closure hs)⟩

theorem reverse_flight (h : Flight f g σ S u v) : Flight f g (-σ) S v u := by
  obtain ⟨hu,hv,a,b,T,hT,x,hx,he,hh⟩ := h
  let r := fun t => T-t
  have hm : MapsTo r (Icc 0 T) (Icc 0 T) :=
    fun _ h => ⟨sub_nonneg.mpr h.2,sub_le_self T h.1⟩
  have hs : MapsTo r (Ioo 0 T) (Ioo 0 T) :=
    fun _ h => ⟨sub_pos.mpr h.2,sub_lt_self T h.1⟩
  refine ⟨hv,hu,b,a,T,hT,x ∘ r,?_,by simp [r,hx.1],fun t ht => hh _ (hs ht)⟩
  unfold Follows at *
  rw [uIcc_of_le hT.le] at hx ⊢
  refine ⟨by simp [r,he],hx.2.1.comp (continuous_const.sub continuous_id).continuousOn hm,?_⟩
  intro t ht
  have dr : HasDerivAt r (-1) t := (hasDerivAt_id' t).const_sub T
  simpa only [smul_smul,neg_one_mul,Function.comp_apply] using!
    (hx.2.2 _ (hm ht)).scomp t dr.hasDerivWithinAt hm

theorem Passage.reverse (h : Passage f g σ S u v) : Passage f g (-σ) S v u :=
  ⟨h.2.1,h.1,reverse_flight h.2.2⟩

theorem flight_unique (h : Flight f g σ S u v) (h' : Flight f g σ S u w) : v = w := by
  obtain ⟨_,hv,_,_,T,hT,x,hx,he,hh⟩ := h
  obtain ⟨_,hw,_,_,R,hR,y,hy,he',hh'⟩ := h'
  rcases lt_trichotomy T R with hl | rfl | hl
  · have heq := plane_unique hx (follows_mono hy ((uIcc_of_le hR.le).symm ▸
      (show T ∈ Icc 0 R from ⟨hT.le,hl.le⟩))) right_mem_uIcc
    exact (hh' T ⟨hT,hl⟩ ((he.symm.trans heq) ▸ hv)).elim
  · exact he.symm.trans ((plane_unique hx hy right_mem_uIcc).trans he')
  · have heq := plane_unique hy (follows_mono hx ((uIcc_of_le hT.le).symm ▸
      (show R ∈ Icc 0 T from ⟨hR.le,hl.le⟩))) right_mem_uIcc
    exact (hh R ⟨hR,hl⟩ ((he'.symm.trans heq) ▸ hw)).elim

def shot (f g : BiPoly) (σ : ℝ) (S : Set Plane) (H : Plane → ℝ) (r : ℝ) : ℝ :=
  open Classical in
    if h : ∃ s, ∃ u v, H u = r ∧ H v = s ∧ Flight f g σ S u v then h.choose else 0

variable {H : Plane → ℝ}

theorem shot_eq (hi : InjOn H S) (h : Flight f g σ S u v) :
    shot f g σ S H (H u) = H v := by
  have he : ∃ s, ∃ a b, H a = H u ∧ H b = s ∧ Flight f g σ S a b := ⟨H v,u,v,rfl,rfl,h⟩
  rw [shot,dite_eq_left he]
  obtain ⟨a,b,ha,hb,hf⟩ := he.choose_spec
  have : a = u := hi hf.1 h.1 ha
  subst a
  exact hb.symm.trans (congrArg H (flight_unique hf h))

theorem shot_back (hi : InjOn H S) (h : Flight f g σ S u v) :
    shot f g (-σ) S H (shot f g σ S H (H u)) = H u := by
  rw [shot_eq hi h,shot_eq hi (reverse_flight h)]

end
end SmalePugh.Proof
end

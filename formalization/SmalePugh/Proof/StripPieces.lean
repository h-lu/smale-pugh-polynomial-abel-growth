module

public import SmalePugh.Proof.StripSection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# The four pieces avoid the closed section except at their designated endpoints
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Compress
open Support Support.Flow Support.Lens Support.Compression Support.Planar
@[expose] public section

def Portion (f g : BiPoly) (m : ℕ) (η e δ σ : ℝ)
    (i j k l : Bool) (a b : ℝ) :=
  ∃ u v, AtCut m η e δ σ i j a u ∧ AtCut m η e δ σ k l b v ∧
    (field f g u).1 ≠ 0 ∧ (field f g v).1 ≠ 0 ∧ Piece f g σ (closure (sectionSet m η δ)) u v

variable {f g : BiPoly} {m : ℕ} {η e δ σ a b c ε T : ℝ}
    {i j k l r s : Bool} {x : ℝ → Plane} {h : ℝ → ℝ}

theorem Portion.append (hη : 0 < η) (he : 0 < e) (hδ : Small δ) (hσ : σ ∈ signs)
    (p : Portion f g m η e δ σ i j k l a b) (q : Portion f g m η e δ σ k l r s b c)
    (hkl : k = true ∨ l = true) : Portion f g m η e δ σ i j r s a c := by
  obtain ⟨u,v,hu,hv,hu',_,hp⟩ := p
  obtain ⟨w,z,hw,hz,_,hz',hq⟩ := q
  have heq := AtCut.unique hη he hδ hσ hv hw
  subst w
  refine ⟨u,z,hu,hz,hu',hz',hp.append hq ?_⟩
  rcases hkl with rfl|rfl
  · exact right_avoids m η hδ hv.1
  exact outer_avoids hσ δ hv.2.2

theorem Portion.passage (p : Portion f g m η e δ σ false false false false a b) :
    ∃ u v, H m η e u = a ∧ H m η e v = b ∧ Passage f g σ (sectionSet m η δ) u v := by
  obtain ⟨u,v,hu,hv,hu',hv',hp⟩ := p
  exact ⟨u,v,hu.2.1,hv.2.1,hu.section,hv.section,
    subset_closure hu.section,subset_closure hv.section,hu',hv',hp⟩

theorem first_strict (hT : 0 < T) (hx : Follows (fun _ y => σ • field f g y) 0 T (x 0) x)
    (hp : ∀ s ∈ Icc 0 T, 0 < σ*(field f g (x s)).1) :
    StrictMonoOn (fun s => (x s).1) (Icc 0 T) := by
  apply Turn.raising (y := fun s => σ*(field f g (x s)).1)
  unfold Follows at hx
  rw [uIcc_of_le hT.le] at hx
  intro s hs
  exact ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
    (hx.2.2 s hs),hp s hs⟩

theorem active_piece (hleg : Leg f g m η e δ σ a ε false h) :
    ∃ b, Portion f g m η e δ σ false false true false a b ∧ |b-h (1-δ^2)| < ε := by
  obtain ⟨T,hT,x,hx,ha,hH,hb,hm⟩ := hleg
  simp only [Bool.false_eq_true,ite_false] at ha hb hm
  have h₀ := left_mem_Icc.mpr hT.le
  have h₁ := right_mem_Icc.mpr hT.le
  have hs := first_strict hT hx (fun s h => (hm s h).2.2.2)
  refine ⟨H m η e (x T),⟨x 0,x T,⟨ha,hH,(hm 0 h₀).2.2.1⟩,⟨hb,rfl,(hm T h₁).2.2.1⟩,
    right_ne_zero_of_mul (hm 0 h₀).2.2.2.ne',right_ne_zero_of_mul (hm T h₁).2.2.2.ne',
    T,hT,x,hx,rfl,?_⟩,by rw [← hb]; exact (hm T h₁).2.1⟩
  intro s ht hmem
  exact (hs h₀ (Ioo_subset_Icc_self ht) ht.1).ne (ha.trans (section_closed hmem).1.symm)

theorem outer_piece (hσ : σ ∈ signs)
    (hleg : Leg f g m η e δ σ a ε true (fun _ => a)) :
    ∃ b, Portion f g m η e δ σ true true false true a b ∧ |b-a| < ε := by
  obtain ⟨T,hT,x,hx,ha,hH,hb,hm⟩ := hleg
  simp only [ite_true] at ha hb hm
  have h₀ := left_mem_Icc.mpr hT.le
  have h₁ := right_mem_Icc.mpr hT.le
  exact ⟨H m η e (x T),⟨x 0,x T,⟨ha,hH,(hm 0 h₀).2.2.1⟩,⟨hb,rfl,(hm T h₁).2.2.1⟩,
    right_ne_zero_of_mul (hm 0 h₀).2.2.2.2.ne,right_ne_zero_of_mul (hm T h₁).2.2.2.2.ne,
    T,hT,x,hx,rfl,fun s hs => outer_avoids hσ δ (hm s (Ioo_subset_Icc_self hs)).2.2.1⟩,
    (hm T h₁).2.1⟩

theorem connecting_piece (hδ : Small δ)
    (hc : Connection f g m η e δ σ i a b) :
    Portion f g m η e δ σ i (!i) i i a b := by
  obtain ⟨T,hT,x,hx,ha,hb,h₀,h₁,hu,hv,_,hs,hf,hg⟩ := hc
  have he : centerU σ (!i) = if i then 1 else 1+σ := by cases i <;> rfl
  refine ⟨x 0,x T,⟨ha,h₀,?_⟩,⟨hb,h₁,?_⟩,hf,hg,T,hT,x,hx,rfl,?_⟩
  · rw [ratio,ha,he]; exact hu
  · rw [ratio,hb]; exact hv
  intro s ht hmem
  have h := hs _ ht
  rw [(section_closed hmem).1] at h
  cases i
  · exact lt_irrefl _ h
  exact (cut_lt hδ).not_gt h

end
end SmalePugh.Proof.Compress
end

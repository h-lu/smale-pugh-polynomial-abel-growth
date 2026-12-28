module

public import SmalePugh.Proof.FourSites
import Mathlib.Tactic.Linarith

/-!
# Disjoint open zones witnessing an interior sign change
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Nodes
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Generic Polynomial

variable {g : Polynomial ℝ} {x y s : ℝ}

theorem signed_zone {a b : ℝ} (h : 0 < s * g.eval x) (hx : x ∈ Ioo a b) :
    ∃ U : Set ℝ, IsOpen U ∧ OrdConnected U ∧ U.Nonempty ∧ U ⊆ Ioo a b ∧
      ∀ t ∈ U, 0 < s * g.eval t := by
  have hu : IsOpen {t | 0 < s * g.eval t} := isOpen_lt continuous_const
    (continuous_const.mul g.continuous)
  obtain ⟨l,u,hlu,he⟩ := (hu.inter isOpen_Ioo).exists_Ioo_subset ⟨x,h,hx⟩
  exact ⟨Ioo l u,isOpen_Ioo,ordConnected_Ioo,nonempty_Ioo.mpr hlu,he.trans inter_subset_right,
    fun t ht => (he ht).1⟩

theorem layout_of_order (hs : s ∈ signs) (hx : x ∈ Ioo (0:ℝ) 1) (hy : y ∈ Ioo (0:ℝ) 1)
    (hxy : x < y) (h₁ : 0 < s*g.eval x) (h₂ : 0 < -s*g.eval y) :
    ∃ a, Layout.Fits a g := by
  obtain ⟨c,hc,hc'⟩ := exists_between hxy
  obtain ⟨U,hU⟩ := signed_zone h₁ (show x ∈ Ioo 0 c from ⟨hx.1,hc⟩)
  obtain ⟨V,hV⟩ := signed_zone h₂ (show y ∈ Ioo c 1 from ⟨hc',hy.2⟩)
  have h₀ := hx.1.trans hc
  have h₃ := hc'.trans hy.2
  refine ⟨⟨c,s,fun j => if j then U else V⟩,⟨h₀,h₃⟩,hs,?_⟩
  intro j
  cases j
  · simpa [sideSign,edge,uIoo_of_gt h₃] using hV
  simpa [sideSign,edge,uIoo_of_lt h₀] using hU

theorem layout_exists : LayoutExists := by
  intro g
  constructor
  · rintro ⟨⟨x,hx,h₁⟩,y,hy,h₂⟩
    rcases lt_trichotomy x y with he|rfl|he
    · exact layout_of_order (by simp [signs] : (1:ℝ) ∈ signs) hx hy he (by simpa) (by simpa)
    · exact (h₁.not_ge h₂.le).elim
    exact layout_of_order (by simp [signs] : (-1:ℝ) ∈ signs) hy hx he (by simpa) (by simpa)
  rintro ⟨a,ha⟩
  obtain ⟨_,_,⟨x,hx⟩,hu,h₁⟩ := ha.2.2 true
  obtain ⟨_,_,⟨y,hy⟩,hv,h₂⟩ := ha.2.2 false
  have hl : x ∈ Ioo 0 a.cut := (uIoo_of_lt ha.1.1) ▸ hu hx
  have hr : y ∈ Ioo a.cut 1 := (uIoo_of_gt ha.1.2) ▸ hv hy
  have hx' : x ∈ Ioo (0:ℝ) 1 := ⟨hl.1,hl.2.trans ha.1.2⟩
  have hy' : y ∈ Ioo (0:ℝ) 1 := ⟨ha.1.1.trans hr.1,hr.2⟩
  have h₃ := h₁ x hx
  have h₄ := h₂ y hy
  rcases sign_cases ha.2.1 with he|he
  · simp [sideSign,he] at h₃ h₄
    exact ⟨⟨x,hx',h₃⟩,y,hy',h₄⟩
  simp [sideSign,he] at h₃ h₄
  exact ⟨⟨y,hy',h₄⟩,x,hx',h₃⟩

end
end SmalePugh.Proof.Nodes
end

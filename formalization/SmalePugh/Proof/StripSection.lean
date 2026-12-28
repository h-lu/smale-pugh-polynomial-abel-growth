module

public import SmalePugh.Proof.Chain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Uniqueness at the four cuts and regularity of the first section
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Compress
open Support Support.Flow Support.Lens Support.Compression Support.Planar
@[expose] public section

open scoped ContDiff

def cut (δ : ℝ) (right : Bool) := if right then 1-δ^2 else δ^2
def ratio (m : ℕ) (η : ℝ) (x : Plane) := x.2/graph m η x.1

def AtCut (m : ℕ) (η e δ σ : ℝ) (right outer : Bool) (a : ℝ) (x : Plane) :=
  x.1 = cut δ right ∧ H m η e x = a ∧ |ratio m η x-centerU σ outer| < 1/4

variable {m : ℕ} {η e δ σ a b t u v : ℝ} {right outer : Bool} {x y : Plane}

theorem cut_lt (hδ : Small δ) : δ^2 < 1-δ^2 := by nlinarith [hδ.1,hδ.2]

theorem cut_nonneg (hδ : Small δ) (o : Bool) : 0 ≤ cut δ o := by
  cases o
  · exact sq_nonneg _
  exact (sq_nonneg _).trans (cut_lt hδ).le

theorem window_inj (hσ : σ ∈ signs) (hu : |u-centerU σ outer| < 1/4)
    (hv : |v-centerU σ outer| < 1/4) (he : F u = F v) : u = v := by
  have hf (w : ℝ) : 1+σ*(σ*(w-1)) = w := by rw [sign_twice hσ]; ring
  have hu' := (in_window (r := σ*(u-1)) (o := outer) hσ).mp (by rw [hf]; exact hu)
  have hv' := (in_window (r := σ*(v-1)) (o := outer) hσ).mp (by rw [hf]; exact hv)
  have h : σ*cubic (σ*(u-1)) = σ*cubic (σ*(v-1)) := by
    rw [← F_cubic hσ,← F_cubic hσ,hf,hf,he]
  exact sub_left_inj.mp (mul_left_cancel₀ (sign_ne hσ)
    (cubic_inj outer hu' hv' (mul_left_cancel₀ (sign_ne hσ) h)))

theorem same_vertical (hη : 0 < η) (he : 0 < e) (hσ : σ ∈ signs)
    (ht : 0 ≤ x.1) (hx : |ratio m η x-centerU σ outer| < 1/4)
    (hy : |ratio m η y-centerU σ outer| < 1/4)
    (hxy : x.1 = y.1) (hH : H m η e x = H m η e y) : x = y := by
  have hr := window_inj hσ hx hy (div_left_inj₀ he.ne' |>.mp hH)
  unfold ratio at hr
  rw [← hxy] at hr
  exact Prod.ext hxy ((div_left_inj₀ (graph_pos m hη ht).ne').mp hr)

theorem AtCut.unique (hη : 0 < η) (he : 0 < e) (hδ : Small δ) (hσ : σ ∈ signs)
    (hx : AtCut m η e δ σ right outer a x) (hy : AtCut m η e δ σ right outer a y) : x = y :=
  same_vertical hη he hσ (hx.1.symm ▸ cut_nonneg hδ right) hx.2.2 hy.2.2
    (hx.1.trans hy.1.symm) (hx.2.1.trans hy.2.1.symm)

theorem AtCut.section (hx : AtCut m η e δ σ false false a x) :
    x ∈ sectionSet m η δ := ⟨hx.1,hx.2.2⟩

theorem section_closed (hx : x ∈ closure (sectionSet m η δ)) :
    x.1 = δ^2 ∧ |ratio m η x-1| ≤ 1/4 := by
  let S := {r : ℝ | |r / graph m η (δ^2)-1| ≤ 1/4}
  have hc : IsClosed S := isClosed_le (by fun_prop) continuous_const
  have hs : sectionSet m η δ ⊆ {δ^2} ×ˢ S := by
    rintro z ⟨hz,hh⟩
    rw [hz] at hh
    exact ⟨hz,hh.le⟩
  obtain ⟨ht,hu⟩ := closure_minimal hs (isClosed_singleton.prod hc) hx
  change x.1 = δ^2 at ht
  unfold ratio
  rw [ht]
  exact ⟨rfl,hu⟩

theorem outer_avoids (hσ : σ ∈ signs) (δ : ℝ)
    (hx : |ratio m η x-(1+σ)| < 1/4) : x ∉ closure (sectionSet m η δ) := by
  intro hh
  have h := (section_closed hh).2
  have he := abs_sub_le (1+σ) (ratio m η x) 1
  rw [abs_sub_comm (1+σ) (ratio m η x),add_sub_cancel_left,sign_abs hσ] at he
  linarith

theorem right_avoids (m : ℕ) (η : ℝ) (hδ : Small δ) (ht : x.1 = cut δ true) :
    x ∉ closure (sectionSet m η δ) :=
  fun h => (cut_lt hδ).ne ((section_closed h).1.symm.trans ht)

theorem strip_regular (m : ℕ) (hη : 0 < η) (he : 0 < e) (δ : ℝ) :
    RegularSection (sectionSet m η δ) (H m η e) := by
  let w := graph m η (δ^2)
  have hp : 0 < w := graph_pos m hη (sq_nonneg _)
  let J := {y : ℝ | |y/w-1| < 1/4}
  refine ⟨?_,δ^2,J,isOpen_lt (by fun_prop) continuous_const,?_,?_⟩
  · rintro a ⟨ha,hu⟩ b ⟨hb,hv⟩ hh
    exact same_vertical (outer := false) hη he (show (1:ℝ) ∈ signs by simp [signs])
      (ha.symm ▸ sq_nonneg _) hu hv (ha.trans hb.symm) hh
  · ext z
    change (z.1 = δ^2 ∧ _) ↔ z.1 = δ^2 ∧ z.2 ∈ J
    exact and_congr_right fun ht => by rw [ht]; rfl
  intro y hy
  have hd := ((F_deriv (y/w)).comp y ((hasDerivAt_id' y).div_const w)).div_const e
  constructor
  · have hs : ContDiff ℝ ω (fun z : ℝ => F (z/w)/e) := by unfold F; fun_prop
    exact hs.contDiffAt.analyticAt
  · change deriv (fun z => F (z/w)/e) y ≠ 0
    simp only [Function.comp_apply] at hd
    rw [hd.deriv]
    have hu : 0 < -3*(y/w)^2+6*(y/w)-2 := by
      obtain ⟨h₁,h₂⟩ := abs_lt.mp (show |y/w-1| < 1/4 from hy)
      nlinarith
    exact (div_pos (mul_pos hu (div_pos one_pos hp)) he).ne'

end
end SmalePugh.Proof.Compress
end

module

public import SmalePugh.Proof.SimpleStability
import Mathlib.Tactic.Linarith

/-!
# Preserving the lower counts while making the extra graph hyperbolic
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Generic
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Polynomial
variable {P g : Polynomial ℝ}

@[simp] theorem preserveB_zero (g P : Polynomial ℝ) : preserveB g P 0 = RationalPair g P := by
  simp [preserveB]

theorem reference_near (hg : ChangesSign g) (hp : PositiveLoop P) :
    ∀ᶠ s in 𝓝[≠] (0:ℝ), let Q := line P (window g) s
      PositiveLoop Q ∧ Q.eval 0 = P.eval 0 ∧ Q.natDegree ≤ max P.natDegree (g.natDegree+2) ∧
      base P ∈ branch (preserveB g P s) 1 ∧ RationalGraph (preserveB g P s) (base P) := by
  obtain ⟨h,h'⟩ := test_derivative hg hp
  filter_upwards [(loop_near g hp).filter_mono nhdsWithin_le_nhds,
    h.eventually_ne (c := 0) h'.ne] with s hs hn
  refine ⟨hs,by simp [line,window],(line_degree _ _ _).trans
    (max_le_max le_rfl (window_degree _)),?_,?_⟩
  · exact line_base P g s ▸ graph_hyperbolic hs hn
  · exact line_base P g s ▸ reference_graph g hs

theorem extra_graph : ExtraGraph := by
  intro g P hg hp
  have he : varied P g = line P (window g) := by ext; simp [varied,line,window,mul_assoc]
  dsimp only
  rw [he]
  exact ⟨reference_graph g hp,fun t ht => reference_path g hp (Icc_subset_uIcc ht),
    reference_multiplier g hp,(test_derivative hg hp).1,(test_derivative hg hp).2,by
      intro N hn hm
      have h₁ := (preserveB_family g P).picked (s := 0) (N := N) (isOpen_Ioo (a := 0)
        (b := base P)) (by rw [preserveB_zero,picked_below (reference_closed g hp)]; exact hn)
      have h₂ := (preserveB_family g P).picked (s := 0) (N := N) (isOpen_Iio (a := 0))
        (by rw [preserveB_zero,picked_negative]; exact hm)
      filter_upwards [reference_near hg hp,(h₁.and h₂).filter_mono nhdsWithin_le_nhds]
        with s hs hh
      rw [picked_below hs.2.2.2.1.2.1,picked_negative] at hh
      exact ⟨hs.1,hs.2.1,hs.2.2.1,hs.2.2.2.1,hs.2.2.2.2,hh⟩⟩

end
end SmalePugh.Proof.Generic
end

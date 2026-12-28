module

public import SmalePugh.Proof.TurnFlight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Both signed transitions in the original section coordinate
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Compress
open Support Support.Flow Support.Lens Support.Compression Support.Planar
@[expose] public section

namespace Design
open Turn
variable (D : Design) {o : Bool} {σ e δ a ε z t s : ℝ} {x : ℝ → ℝ} {f g : BiPoly}

theorem turn_height (hη : 0 < D.η) (hσ : σ ∈ signs) (hδ : Small δ)
    (o : Bool) (e a : ℝ) (x : ℝ → ℝ) (s : ℝ) :
    H D.m D.η e (D.turnPath o σ δ a x s) = σ*(cubic (run o a s)/e) := by
  rw [turnPath,D.place_H (D.G_pos hη (coord_inside hδ o x s).1.le).ne',gap,F_cubic hσ,mul_div_assoc]

theorem turn_cut (o : Bool) (σ δ a : ℝ) (hs : x s = 0) :
    (D.turnPath o σ δ a x s).1 = if o then 1-δ^2 else δ^2 := by
  simp [turnPath,place,coordinate,hs]

theorem turn_window (hη : 0 < D.η) (hσ : σ ∈ signs) (hδ : Small δ)
    (x : ℝ → ℝ) (hs : x s = 0) {b : Bool} (hw : run o a s ∈ window b) :
    |(D.turnPath o σ δ a x s).2/graph D.m D.η (if o then 1-δ^2 else δ^2) -
      centerU σ b| < 1/4 := by
  rw [← D.turn_cut o σ δ a hs,turnPath,D.ratio (D.G_pos hη (coord_inside hδ o x s).1.le).ne']
  exact (in_window hσ).mpr hw

theorem turn_transverse (hη : 0 < D.η) (hδ : Small δ) (hf : D.realizes e δ f g)
    (hs : D.sweep o σ e δ a s (x s) ≠ 0) :
    (field f g (D.turnPath o σ δ a x s)).1 ≠ 0 := by
  rw [turnPath,D.field_first hη hf (coord_inside hδ o x s)]
  exact mul_ne_zero (D.J_pos hη (coord_inside hδ o x s)).ne'
    (right_ne_zero_of_mul (div_ne_zero_iff.mp hs).1)

theorem realize_turn (hη : 0 < D.η) (hσ : σ ∈ signs) (he : 0 < e) (hδ : Small δ)
    (hf : D.realizes e δ f g) (hi : Good (!o) (e*(σ*a)))
    (ht : D.Trip o σ e δ (start o e (σ*a)) ε (goal o σ D.τ (σ*a)) t x) :
    ∃ b, Connection f g D.m D.η e δ σ o a b ∧
      |b - (if o then factor σ D.τ * a else a)| < ε := by
  let r := start o e (σ*a)
  obtain ⟨T,hT,w,hw,h₀,h₁,hw'⟩ := flight_clock ht.time (D.turnPace_cont hη hδ ht)
    (fun _ h => (D.turnPace_pos hη hδ ht h).le)
    (fun _ h => D.turnPace_pos hη hδ ht (Ioo_subset_Icc_self h))
    (fun _ h => D.turn_velocity hη hδ hf ht h)
  refine ⟨σ*(cubic (run o r t)/e),?_,?_⟩
  · refine ⟨T,hT,w,hw,h₀ ▸ ?_,h₁ ▸ ?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · exact D.turn_cut o σ δ r ht.path.1
    · exact D.turn_cut o σ δ r ht.hit
    · rw [h₀,D.turn_height hη hσ hδ,run_zero,start,hi.2,mul_div_cancel_left₀ _ he.ne',
        sign_twice hσ]
    · rw [h₁,D.turn_height hη hσ hδ]
    · rw [h₀,show (if o then (1:ℝ) else 1+σ) = centerU σ (!o) by cases o <;> rfl]
      exact D.turn_window hη hσ hδ x ht.path.1 (by rw [run_zero]; exact hi.1)
    · rw [h₁]
      exact D.turn_window hη hσ hδ x ht.hit ht.output
    · intro u hu
      obtain ⟨s,hs,hsu,_⟩ := hw' u hu
      dsimp only
      rw [hsu]
      refine ⟨coord_inside hδ o x s,?_⟩
      have hp := D.G_pos hη (coord_inside hδ o x s).1.le
      change 0 < σ*(D.G _*(1+σ*run o r s)-D.G (coordinate o δ x s))
      rw [mul_add,mul_one,add_sub_cancel_left,mul_left_comm σ,sign_twice hσ]
      exact mul_pos hp (ht.radial s hs).1
    · intro u hu
      obtain ⟨s,_,hsu,hs⟩ := hw' u (Ioo_subset_Icc_self hu)
      rw [hsu]
      have hh := past_cut o hδ (height_lt hδ (ht.pos s (hs hu)))
      cases o <;> exact hh
    · rw [h₀]
      exact D.turn_transverse hη hδ hf ht.beginSpeed.ne'
    · rw [h₁]
      exact D.turn_transverse hη hδ hf ht.endSpeed.ne
  · have hu : (if o then factor σ D.τ*a else a) = σ*goal o σ D.τ (σ*a) := by
      unfold goal
      rw [mul_left_comm,sign_twice hσ]
      split <;> simp
    rw [hu,← mul_sub,abs_mul,sign_abs hσ,one_mul]
    exact ht.close

end Design

end
end SmalePugh.Proof.Compress
end

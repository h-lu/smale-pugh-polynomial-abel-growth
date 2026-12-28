module

public import SmalePugh.Proof.ScaleOuterSpeed
import Mathlib.Tactic.Linarith

/-!
# Positive limiting heights along all intermediate approaches to a site
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Scales
open SmalePugh.Support
@[expose] public section


open Polynomial Nodes Kinetics Gaps Support.Growth Real

namespace Chosen
variable {d : Construction} (a : Chosen d)


variable {α : Type} {l : Ultrafilter α} {δ r : α → ℝ}

theorem outer_size (i : Bool) (u : Tag) (ho : Outer l δ r) :
    ∃ (W : α → ℝ) (f : ℝ → ℝ) (b : ℝ), 0 < f 1 ^ 2 + b ∧
      (∀ᶠ j in (l : Filter α), wide d (δ j) (r j) ≤ W j) ∧
      LocalLimit l (fun j v => (d.P (δ j)).eval (readAt (d.b.s.x u) (r j) v)/W j) f ∧
      Tendsto (fun j => a.start i u (δ j) (W j)) l (𝓝 b) := by
  obtain ⟨f,hf,hp⟩ := (d.patch u).far ho
  let w := fun j => wide d (δ j) (r j)
  rcases u with ⟨h,k⟩
  by_cases hi : h = i
  · subst h
    refine ⟨w,f,0,by simpa using sq_pos_of_pos hf,Eventually.of_forall fun _ => le_rfl,hp,?_⟩
    apply tendsto_const_nhds.congr'
    filter_upwards [ho.small.eventually (a.active i k)] with j he
    rw [start,he,mul_zero,zero_div]
  have he : h = !i := by cases i <;> cases h <;> simp_all
  subst h
  let y j := d.η (δ j)
  have hw : ∀ᶠ j in (l : Filter α), 0 < w j ∧ 0 < y j :=
    (wide_pos d ho).and ((outer_facts ho).mono fun _ h => d.η_pos h.1)
  obtain ⟨z,hz,h₁,h₂⟩ := ratio_limit hw
  refine ⟨fun j => w j+y j,fun v => z*f v,(1-z)^2,?_,
    hw.mono fun _ h => le_add_of_nonneg_right h.2.le,fun v => ?_,?_⟩
  · by_cases h : z = 0
    · simp [h]
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (mul_ne_zero h hf.ne')) (sq_nonneg _)
  · refine ((h₁.comp tendsto_fst).mul (hp v)).congr' ?_
    filter_upwards [tendsto_fst.eventually hw] with p he
    have hv := he.1
    change w p.1/(w p.1+y p.1) * (_/w p.1) = _
    rw [div_mul_div_comm,mul_comm _ (w p.1),mul_div_mul_left _ _ hv.ne']
  refine (h₂.pow 2).congr' ?_
  filter_upwards [ho.small.eventually (a.inactive i k)] with j hj
  rw [start,hj,div_pow]

theorem far (i : Bool) (u : Tag) :
    Beyond (d.b.s.x u) d.τ (a.signSpeed i) (a.U i) := by
  apply beyond_of_limit
  intro β m δ r ho
  obtain ⟨W,f,b,hf,hw,hp,hs⟩ := a.outer_size i u ho
  have hpos : ∀ᶠ j in (m : Filter β), 0 < W j :=
    ((wide_pos d ho).and hw).mono fun _ h => h.1.trans_le h.2
  have ht := wide_floor ho hw
  have he : Tendsto (fun j => r j*d.η (δ j)/W j) (m : Filter β) (𝓝 0) :=
    outer_linear (k := 3*d.half) ho d.p.even (by have := d.qlarge; omega) (wide_bulk hw)
  have hu := a.quiet i ho.small ho.near hpos ht hp hs he (a.outer_push i u ho hw)
  refine ⟨W,_,hf,hpos,ht,?_,?_⟩
  · simpa only [rescaled,readAt,mul_one] using local_at_one hu
  simpa only [readAt,mul_one] using local_at_one (a.outer_speed i u ho hw)

end Chosen

end
end SmalePugh.Proof.Scales
end

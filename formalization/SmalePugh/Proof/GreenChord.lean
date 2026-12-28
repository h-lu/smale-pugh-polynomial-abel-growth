module

public import SmalePugh.Proof.GreenForm

/-!
# Clockwise integral as the negative of a chord integral
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Lens
open Support Support.Lens Support.Flow
@[expose] public section

variable {α b : ℝ}

theorem bottom_lt (hα : 0 < α) (hb : b ∈ Ioo 0 (peak α)) :
    bottom α b < top α b :=
  (bottom_spec hα hb).1.2.trans (top_spec hα hb).1.1

theorem bottom_pos (hα : 0 < α) (hb : b ∈ Ioo 0 (peak α)) {z : ℝ}
    (hz : z ∈ uIcc (bottom α b) (top α b)) : 0 < z := by
  rw [uIcc_of_le (bottom_lt hα hb).le] at hz
  exact (bottom_spec hα hb).1.1.trans_le hz.1

theorem left_cont (α b : ℝ) {z : ℝ} (hz : 0 < z) : ContinuousAt (left α b) z :=
  continuousAt_const.sub (width_cont α b hz)

theorem right_cont (α b : ℝ) {z : ℝ} (hz : 0 < z) : ContinuousAt (right α b) z :=
  continuousAt_const.add (width_cont α b hz)

def chords (α b : ℝ) (F : ℝ → ℝ → ℝ) : ℝ :=
  ∫ z in bottom α b..top α b, ∫ t in left α b z..right α b z, F t z

namespace Frame

variable (A : Frame) (p : Horizontal A.α A.c.S₀)

theorem along_branch (hb : b ∈ Ioo 0 (peak A.α)) {u v : ℝ} {f : ℝ → ℝ}
    (hf : ∀ z : ℝ, 0 < z → ContinuousAt f z)
    (he : ∀ t ∈ uIcc u v, (circuit A.α b t).1 = f (circuit A.α b t).2) :
    let Z := fun s => (circuit A.α b s).2
    let Y := A.signal b + p.P ∘ circuit A.α b
    Y v - Y u = ∫ z in Z u..Z v, p.form A.c.R₀ (f z,z) := by
  let Z := fun s => (circuit A.α b s).2
  let g := fun z => p.form A.c.R₀ (f z,z)
  have hz : ContDiff ℝ 1 Z := (circuit_C1 A.positive hb).snd
  have hc := (hz.continuous_deriv le_rfl).continuousOn (s := uIcc u v)
  have hg : ContinuousOn g (Z '' uIcc u v) := by
    rintro _ ⟨s,_,rfl⟩
    have hp : 0 < Z s := (point_inside A.positive s hb).2.1
    exact ((p.form_cont A.c.R₀ (x := (f (Z s),Z s)) hp).comp
      (f := fun z => (f z,z)) ((hf _ hp).prodMk continuousAt_id)).continuousWithinAt
  have hd (s) (_ : s ∈ uIcc u v) := (hz.differentiable one_ne_zero s).hasDerivAt
  dsimp only
  rw [← intervalIntegral.integral_comp_mul_deriv' hd hc hg]
  symm
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro s hs
    have hh : (f (Z s), Z s) = circuit A.α b s := Prod.ext (he s hs).symm rfl
    simp only [Function.comp_apply,g,hh]
    exact A.form_along p s hb
  exact ((hg.comp hz.continuous.continuousOn (mapsTo_image _ _)).mul hc).intervalIntegrable

theorem variation_chords (hb : b ∈ Ioo 0 (peak A.α)) :
    A.variation b = -chords A.α b (density A.α A.c.R₀ A.c.S₀) := by
  let p := (Horizontal.exists_horizontal A.α A.c.S₀).some
  have hl := A.along_branch p hb (u := 0) (v := 3/2)
    (fun _ => left_cont A.α b) (by
      rw [uIcc_of_le (by norm_num)]
      exact fun _ h => point_left A.positive hb h.2)
  have hr := A.along_branch p hb (u := 3/2) (v := 3)
    (fun _ => right_cont A.α b) (by
      rw [uIcc_of_le (by norm_num)]
      exact fun _ h => point_right A.positive hb h.1)
  have hs : A.signal b 0 = 0 := by simp [signal]
  simp only [Function.comp_apply,Pi.add_apply,circuit,hs,point_closed A.positive hb] at hl hr
  rw [intervalIntegral.integral_symm] at hr
  have hc (f : ℝ → ℝ) (hf : ∀ z, 0 < z → ContinuousAt f z) :
      IntervalIntegrable (fun z => p.form A.c.R₀ (f z,z)) MeasureTheory.volume
        (bottom A.α b) (top A.α b) := by
    apply ContinuousOn.intervalIntegrable
    intro z hz
    have hp := bottom_pos A.positive hb hz
    exact ((p.form_cont A.c.R₀ (x := (f z,z)) hp).comp
      (f := fun z => (f z,z)) ((hf _ hp).prodMk continuousAt_id)).continuousWithinAt
  have he : chords A.α b (density A.α A.c.R₀ A.c.S₀) =
      ∫ z in bottom A.α b..top A.α b, p.form A.c.R₀ (right A.α b z,z) -
        p.form A.c.R₀ (left A.α b z,z) :=
    intervalIntegral.integral_congr fun _ hz => p.form_integral _ _ _ (bottom_pos A.positive hb hz)
  rw [he,intervalIntegral.integral_sub (hc _ (fun _ => right_cont A.α b))
    (hc _ (fun _ => left_cont A.α b))]
  unfold bottom top variation
  linear_combination hl + hr

end Frame

end
end SmalePugh.Proof.Lens
end

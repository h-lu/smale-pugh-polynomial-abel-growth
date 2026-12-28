module

public import SmalePugh.Proof.LowMoments
import Mathlib.Tactic.Linarith

/-!
# Nonvanishing for square roots up to and including both limiting levels
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Radical
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Polynomial Cub

theorem vanish_test {f : ℝ → ℝ} (hf : Killed f) {a b : ℝ}
    (he : ∀ t ∈ Icc (-1:ℝ) 1, f t^2 = a+b*W.eval t) (k : Test) :
    intL (fun t => k.T (f t)) = 0 := by
  have hp := (Killed.cubic (k.A*a^3+k.B*a^2+k.C₁*a)
    (3*k.A*a^2*b+2*k.B*a*b+k.C₁*b)
    (3*k.A*a*b^2+k.B*b^2) (k.A*b^3)).add (hf.scale k.D₁)
  refine Eq.trans (intL_congr ?_) hp.2
  intro t ht
  dsimp only [Test.T]
  rw [show f t^6 = (f t^2)^3 by ring,show f t^4 = (f t^2)^2 by ring,he t ht]
  ring

theorem radicalNonvanishing : RadicalNonvanishing := by
  intro a b hb hv hz
  obtain ⟨h⟩ := hills
  obtain ⟨d⟩ := inverses h
  obtain ⟨m⟩ := nodes d
  have ha : 0 ≤ a := by simpa [W,eval_U] using hv (-1) (by norm_num)
  have hr : 0 ≤ a+(b/1331)*Y h.l := by
    have ht : time h.l ∈ Icc (-1:ℝ) 1 := by
      unfold time; constructor <;> linarith [h.hl.1,h.hl.2]
    have he := (level (time h.l)).1
    rw [show 11*time h.l-1 = h.l from coord_time _] at he
    rw [he]
    convert hv _ ht using 1; ring
  let s : Scale h := ⟨a,b/1331,by exact div_ne_zero hb (by norm_num),ha,hr⟩
  have hs (t : ℝ) : s.a + s.b*Y (coord t) = a+b*W.eval t := by
    rw [coord,(level t).1]
    change a+(b/1331)*_ = _
    ring
  have hk : Killed s.height := by
    refine ⟨s.height_cont,?_⟩
    simp only [intL,Scale.height,Scale.rad,hs]
    exact hz
  have he (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) : s.height t ^ 2 = a+b*W.eval t := by
    rw [Scale.height,Scale.rad,hs,Real.sq_sqrt (hv t ht)]
  have hu := test_integral s m
  rw [quartic_transfer d s] at hu
  exact (right_ne_zero_of_mul hu) (vanish_test hk he (test s m))

end
end SmalePugh.Proof.Radical
end

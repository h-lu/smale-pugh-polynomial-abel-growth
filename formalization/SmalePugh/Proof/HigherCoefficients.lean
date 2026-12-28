module

public import SmalePugh.Proof.FifthCoefficient
public import SmalePugh.Proof.Integral3
public import SmalePugh.Proof.Integral4
public import SmalePugh.Proof.Integral5
import Mathlib.Tactic.Linarith

/-!
# Continuation of the sixth through eighth coefficients, without a nonzero-length assumption
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Cub
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Polynomial

theorem extend_three {f g : ℝ × ℝ × ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (he : ∀ q u h, q ≠ 0 → u ≠ 0 → h ≠ 0 → f (q,u,h) = g (q,u,h)) (q u h : ℝ) :
    f (q,u,h) = g (q,u,h) := by
  refine extend_nonzero (f := fun t => f (t,u,h)) (g := fun t => g (t,u,h))
    (by fun_prop) (by fun_prop) ?_ q
  intro l hl
  refine extend_nonzero (f := fun t => f (l,t,h)) (g := fun t => g (l,t,h))
    (by fun_prop) (by fun_prop) ?_ u
  intro v hv
  exact extend_nonzero (f := fun t => f (l,v,t)) (g := fun t => g (l,v,t))
    (by fun_prop) (by fun_prop) (fun s hs => he l v s hl hv hs) h

theorem K_higher (j : ℕ) (hj : 2 ≤ j) (w n : ℝ) (R : ℝ → ℝ → ℝ → ℝ)
    (hc : Continuous (fun y : ℝ × ℝ × ℝ => R y.1 y.2.1 y.2.2))
    (hR : ∀ q u h, jet (fromPQ (frameP u q w 0) (frameP n q w h) 0 0) j 1 =
      -(q*(u*h)*R q u h)) (q u h : ℝ) (hu : u^2+n^2 = 1) :
    K (frame u n q w 0 h) j = ((-R q u h:ℝ):ℂ) := by
  let f := fun y : ℝ × ℝ × ℝ => K (frame y.2.1 n y.1 w 0 y.2.2) j
  let g := fun y : ℝ × ℝ × ℝ =>
    ((-((y.2.1^2+n^2)*R y.1 y.2.1 ((y.2.1^2+n^2)*y.2.2)) : ℝ) : ℂ)
  have hf : Continuous f := by
    apply (K_continuous j).comp (f := fun y : ℝ × ℝ × ℝ => frame y.2.1 n y.1 w 0 y.2.2)
    apply continuous_pi; intro i
    fin_cases i <;> simp [frame] <;> fun_prop
  have hg : Continuous g := by
    have h := hc.comp (f := fun y : ℝ × ℝ × ℝ => (y.1,y.2.1,(y.2.1^2+n^2)*y.2.2)) (by fun_prop)
    unfold g; unfold Function.comp at h
    fun_prop
  suffices f (q,u,h) = g (q,u,h) by simpa only [f,g,hu,one_mul] using this
  apply extend_three hf hg
  intro l v t hl hv ht
  have e := frame_jet v n l w 0 t j hj
  simp only [mul_zero,sub_zero,hR] at e
  apply mul_left_cancel₀ (mul_ne_zero (Complex.ofReal_ne_zero.mpr hl)
    (Complex.ofReal_ne_zero.mpr (mul_ne_zero hv ht)))
  dsimp only [f,g]
  rw [← e]
  push_cast; ring

theorem simple_frame (q w u : ℝ) : frameP u q w 0 = C u * primitive q w 0 := by
  simp [frameP]

theorem simple_area (q w u n h : ℝ) :
    S1 (frameP u q w 0) (frameP n q w h) 1 = 0 := by
  rw [simple_frame,frameP,integral1,(primitive_ends q w 0).2,accL_formula]
  ring

theorem K6_eval (x : Chart) (hx : x 0^2+x 1^2 = 1) (hg : x 4 = 0) :
    K x 6 = ((-quotient3 (x 2) (x 3) (x 0) (x 1) (x 5) : ℝ) : ℂ) := by
  rw [K_frame,hg]
  refine K_higher 6 (by decide) (x 3) (x 1)
    (fun q u h => quotient3 q (x 3) u (x 1) h) (by unfold quotient3; fun_prop)
    ?_ _ _ _ hx
  intro q u h
  rw [end6 (ends_frame ..) (ends_frame ..),simple_frame,frameP,integral3]

theorem K7_eval (x : Chart) (hx : x 0^2+x 1^2 = 1) (hg : x 4 = 0) :
    K x 7 = ((-quotient4 (x 2) (x 3) (x 0) (x 1) (x 5) : ℝ) : ℂ) := by
  rw [K_frame,hg]
  refine K_higher 7 (by decide) (x 3) (x 1)
    (fun q u h => quotient4 q (x 3) u (x 1) h) (by unfold quotient4; fun_prop)
    ?_ _ _ _ hx
  intro q u h
  rw [end7 (ends_frame ..) (ends_frame ..),simple_area,simple_frame,frameP,integral4]
  ring

theorem K8_eval (x : Chart) (hx : x 0^2+x 1^2 = 1) (hg : x 4 = 0) :
    K x 8 = ((-quotient5 (x 2) (x 3) (x 0) (x 1) (x 5) : ℝ) : ℂ) := by
  rw [K_frame,hg]
  refine K_higher 8 (by decide) (x 3) (x 1)
    (fun q u h => quotient5 q (x 3) u (x 1) h) (by unfold quotient5; fun_prop)
    ?_ _ _ _ hx
  intro q u h
  rw [end8 (ends_frame ..) (ends_frame ..),simple_area,simple_frame,frameP,integral5]
  ring

end
end SmalePugh.Proof.Cub
end

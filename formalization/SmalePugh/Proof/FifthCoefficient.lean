module

public import SmalePugh.Proof.DividedJets
public import SmalePugh.Proof.Integral2
import Mathlib.Tactic.Linarith

/-!
# The fifth coefficient through the two vanishing divisors
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Cub
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Polynomial

theorem chart_five (x : Chart) (ha : x 7 = 0) (hb : x 8 = 0) (hα : x 6 = 0) :
    jet x.data 5 1 = -1024*x 2*x 4*x.beta/169785 := by
  obtain ⟨hp,hq⟩ := chart_primitives x hα
  rw [Chart.data,ha,hb,end5 (PQ_ends x).1 (PQ_ends x).2,hp,hq,integral2,Chart.beta]
  ring

theorem K_five_regular (x : Chart) (hx : x 0^2+x 1^2 = 1)
    (ha : x 7 = 0) (hb : x 8 = 0) (hα : x 6 = 0) (hq : x 2 ≠ 0) (hβ : x.beta ≠ 0) :
    K x 5 = ((-1024*x 4/169785:ℝ) : ℂ) := by
  apply mul_left_cancel₀ (mul_ne_zero (Complex.ofReal_ne_zero.mpr hq)
    (Complex.ofReal_ne_zero.mpr hβ))
  rw [← K_spec x hx hα ha hb 5 (by decide),chart_five x ha hb hα]
  push_cast
  ring

theorem frame_cont {u n q w g h : ℝ → ℝ} (hu : Continuous u) (hn : Continuous n)
    (hq : Continuous q) (hw : Continuous w) (hg : Continuous g) (hh : Continuous h) :
    Continuous (fun s => frame (u s) (n s) (q s) (w s) (g s) (h s)) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [frame] <;> fun_prop

theorem K_five_line (u n q w d β : ℝ) (hx : u^2+n^2 = 1) :
    K (frame u n q w (u*d-n*β) (n*d+u*β)) 5 = ((-1024*(u*d-n*β)/169785:ℝ) : ℂ) := by
  refine extend_nonzero (f := fun t => K (frame u n t w (u*d-n*β) (n*d+u*β)) 5)
    ((K_continuous 5).comp (frame_cont continuous_const continuous_const continuous_id
      continuous_const continuous_const continuous_const)) continuous_const ?_ q
  intro t ht
  refine extend_nonzero (f := fun v => K (frame u n t w (u*d-n*v) (n*d+u*v)) 5)
    (g := fun v => ((-1024*(u*d-n*v)/169785:ℝ) : ℂ))
    ((K_continuous 5).comp (frame_cont continuous_const continuous_const continuous_const
      continuous_const (by fun_prop) (by fun_prop))) (by fun_prop) ?_ β
  intro v hv
  refine K_five_regular (frame u n t w (u*d-n*v) (n*d+u*v)) hx rfl rfl rfl ht ?_
  convert hv using 1
  simp [Chart.beta,frame]
  linear_combination v*hx

theorem K_five (x : Chart) (hx : x 0^2+x 1^2 = 1) :
    K x 5 = ((-1024*x 4/169785:ℝ) : ℂ) := by
  have e := K_five_line (x 0) (x 1) (x 2) (x 3) (x 0*x 4+x 1*x 5) x.beta hx
  have e₁ : x 0*(x 0*x 4+x 1*x 5)-x 1*x.beta = x 4 := by
    rw [Chart.beta]; linear_combination x 4*hx
  have e₂ : x 1*(x 0*x 4+x 1*x 5)+x 0*x.beta = x 5 := by
    rw [Chart.beta]; linear_combination x 5*hx
  rw [e₁,e₂] at e
  exact e

end
end SmalePugh.Proof.Cub
end

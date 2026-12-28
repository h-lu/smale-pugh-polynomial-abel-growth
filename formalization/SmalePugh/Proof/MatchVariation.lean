module

public import SmalePugh.Proof.SquareVariation
public import SmalePugh.Proof.MatchDerivative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Evaluation of the first variation at every regular reciprocal level
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Match
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open scoped unitInterval ContDiff
open Polynomial


open Arc Cubic.Kernels
variable {a k y : ℝ} {H : Data → ℝ}

def halfLevel (a : ℝ) (v : Dir) (y : ℝ) :=
  ∫ t in a..0, (numer v.2).eval t * Real.sqrt (y^2+W.eval t)

theorem halfLevel_eq {x : Arc a 0 ℝ} (ha : Edge a) (hk : k^2 = 2) (hy : 0 < y)
    (v : Dir) (hx : IVP (leftCoeff a v 0) (rightCoeff a v 0) (k/y) x) :
    Arc.J (Arc.coeff a 0 (numer v.2) *
      vertical y (leftCoeff a v 0) (rightCoeff a v 0) x) (final a 0) = halfLevel a v y := by
  apply Arc.J_eq _ (f := fun t => (numer v.2).eval t * Real.sqrt (y^2+W.eval t))
  intro t
  have he : x t = model k y t := by
    have hu := Arc.ivp_of_solves (model_regular ha hk hy)
    unfold leftCoeff rightCoeff at hx
    rw [line_zero] at hx
    rw [hx.unique hu]
    rfl
  rw [ContinuousMap.mul_apply,← vertical_eq hy hk hx,he,model,
    div_div_cancel₀ (show k ≠ 0 by intro e; rw [e] at hk; norm_num at hk)]
  rfl

theorem left_integral (a : ℝ) (v : Dir) (s : ℝ) :
    Arc.J (leftCoeff a v s) (final a 0) =
      Arc.J (Arc.coeff (K := ℝ) a 0 (pair base).1) (final a 0) - a*(s*v.1) := by
  rw [left_coeff,map_add,ContinuousMap.add_apply,
    Arc.J_eq (Arc.const a 0 (s*v.1)) (f := fun _ => s*v.1) (fun _ => const_apply _ _),
    intervalIntegral.integral_const]
  simp [final,sub_eq_add_neg]

set_option maxHeartbeats 900000 in
theorem Half.variation (h : Half a k H) (ha : Edge a) (hk : k^2 = 2) (hy : 0 < y)
    (v : Dir) : HasDerivAt (fun s => square k (H (line v s,y)))
      (a*v.1 - k/2*halfLevel a v y) 0 := by
  obtain ⟨hA,hB⟩ := half_family a v
  have hx : IVP (leftCoeff a v 0) (rightCoeff a v 0) (k/y) (Arc.restrict (model_regular ha hk hy).2.1) := by
    unfold leftCoeff rightCoeff
    rw [line_zero]
    exact Arc.ivp_of_solves (model_regular ha hk hy)
  obtain ⟨x,hx,_,hsol⟩ := Arc.analytic_ivp hA hB (analyticAt_const (v := k/y)) hx
  let Y (s : ℝ) := vertical y (leftCoeff a v s) (rightCoeff a v s) (x s)
  let c (s : ℝ) := Arc.J (Arc.coeff a 0 (numer v.2) * Y s) (final a 0)
  have hc : AnalyticAt ℝ c 0 :=
    ((ContinuousMap.evalCLM ℝ (M := ℝ) (final a 0)).analyticAt _).comp
      (((Arc.J (a := a) (b := 0) (K := ℝ)).analyticAt _).comp
        (analyticAt_const.mul (vertical_analytic y hA hB hx)))
  have h₀ : c 0 = halfLevel a v y := halfLevel_eq ha hk hy v hsol.self_of_nhds
  let C := y^2/4 - Arc.J (Arc.coeff (K := ℝ) a 0 (pair base).1) (final a 0)
  have hd : HasDerivAt (fun s => C + a*(s*v.1) - k/2*(s*c s)) (a*v.1 - k/2*halfLevel a v y) 0 := by
    have hd₁ := (((hasDerivAt_id' (0:ℝ)).mul_const v.1).const_mul a).const_add C
    have hd₂ := ((hasDerivAt_id' (0:ℝ)).mul hc.differentiableAt.hasDerivAt).const_mul (k/2)
    simpa only [h₀,mul_one,one_mul,zero_mul,add_zero] using! hd₁.sub hd₂
  apply hd.congr_of_eventuallyEq
  filter_upwards [hsol] with s hs
  have he : H (line v s,y) = x s (final a 0) :=
    (h.agrees (line v s,y) hy (Arc.out (x s)) ((Arc.ivp_iff_solves (pair (line v s))).mp hs)).trans (Arc.out_final _)
  rw [he,vertical_square hy hk hs,left_integral]
  have he' : rightCoeff a v s * Y s =
      s • (Arc.coeff a 0 (numer v.2)*Y s) := by rw [right_coeff,smul_mul_assoc]
  rw [show rightCoeff a v s * vertical y (leftCoeff a v s) (rightCoeff a v s) (x s) = _
    from he',map_smul,ContinuousMap.smul_apply,smul_eq_mul]
  unfold C c Y
  ring

theorem Shots.limit (S : Shots k) (v : Dir) (hy : 0 < y) :
    S.divided (pin v) y = 2*k*v.1 + PF.level v.2 y := by
  have ht := (S.right.variation (Or.inr rfl) S.hk hy v).sub
    (S.left.variation (Or.inl rfl) S.hk hy v)
  have he : S.divided (pin v) y = k * ((1*v.1-k/2*halfLevel 1 v y) -
      (-1*v.1-k/2*halfLevel (-1) v y)) := by
    rw [divided,Secant.diff,pin,dslope_same]
    exact congrArg (k * ·) ht.deriv
  have hh : PF.level v.2 y = halfLevel (-1) v y - halfLevel 1 v y := by
    have hc : Continuous (fun t => (numer v.2).eval t * Real.sqrt (y^2+W.eval t)) :=
      (numer v.2).continuous.mul (continuous_const.add W.continuous).sqrt
    rw [halfLevel,halfLevel,sub_eq_add_neg,← intervalIntegral.integral_symm,
      intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
    rfl
  rw [he,hh]
  linear_combination (halfLevel (-1) v y - halfLevel 1 v y)/2 * S.hk

end
end SmalePugh.Proof.Match
end

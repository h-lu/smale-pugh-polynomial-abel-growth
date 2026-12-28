module

public import SmalePugh.Proof.AdaptCoordinates
public import SmalePugh.Proof.AnalyticDivision
public import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic.Linarith

/-!
# Families holomorphic in state and real analytic in all variables
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section


open Metric
variable {P Q : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] {p : P} {q : Q}
    {f g : P → ℂ → ℂ} {u : Q → P} {z : ℂ}

def HolomorphicFamily (f : P → ℂ → ℂ) (p : P) (z : ℂ) : Prop :=
  AnalyticAt ℝ (Function.uncurry f) (p,z) ∧
    ∀ᶠ y : P × ℂ in 𝓝 (p,z), AnalyticAt ℂ (f y.1) y.2

namespace HolomorphicFamily

theorem joint (h : HolomorphicFamily f p z) : AnalyticAt ℝ (Function.uncurry f) (p,z) := h.1

theorem slice (h : HolomorphicFamily f p z) : AnalyticAt ℂ (f p) z := h.2.self_of_nhds

theorem near (h : HolomorphicFamily f p z) :
    ∀ᶠ y : P × ℂ in 𝓝 (p,z), HolomorphicFamily f y.1 y.2 :=
  h.1.eventually_analyticAt.and h.2.eventually_nhds

theorem comp (h : HolomorphicFamily f (u q) z) (hu : AnalyticAt ℝ u q) :
    HolomorphicFamily (fun x => f (u x)) q z := by
  have he : AnalyticAt ℝ (fun y : Q × ℂ => (u y.1,y.2)) (q,z) :=
    (hu.comp analyticAt_fst).prod analyticAt_snd
  exact ⟨AnalyticAt.comp (g := Function.uncurry f) (x := (q,z)) (f := fun y : Q × ℂ => (u y.1,y.2)) h.1 he,he.continuousAt.tendsto.eventually h.2⟩

theorem add (h : HolomorphicFamily f p z) (k : HolomorphicFamily g p z) :
    HolomorphicFamily (fun x w => f x w + g x w) p z :=
  ⟨h.1.add k.1,(h.2.and k.2).mono fun _ hx => hx.1.add hx.2⟩

theorem sub (h : HolomorphicFamily f p z) (k : HolomorphicFamily g p z) :
    HolomorphicFamily (fun x w => f x w - g x w) p z :=
  ⟨h.1.sub k.1,(h.2.and k.2).mono fun _ hx => hx.1.sub hx.2⟩

theorem mul (h : HolomorphicFamily f p z) (k : HolomorphicFamily g p z) :
    HolomorphicFamily (fun x w => f x w * g x w) p z :=
  ⟨h.1.mul k.1,(h.2.and k.2).mono fun _ hx => hx.1.mul hx.2⟩

theorem constant {v : P → ℂ} (hv : AnalyticAt ℝ v p) (z : ℂ) :
    HolomorphicFamily (fun x _ => v x) p z :=
  ⟨hv.comp analyticAt_fst,Eventually.of_forall fun _ => analyticAt_const⟩

theorem congr (h : HolomorphicFamily f p z)
    (he : Function.uncurry f =ᶠ[𝓝 (p,z)] Function.uncurry g) : HolomorphicFamily g p z := by
  refine ⟨h.1.congr he,?_⟩
  filter_upwards [h.2,he.eventuallyEq_nhds] with y hy he'
  exact hy.congr (he'.comp_tendsto (tendsto_const_nhds.prodMk_nhds tendsto_id))

theorem deriv_state (h : HolomorphicFamily f p z) :
    HolomorphicFamily (fun x => deriv (f x)) p z := by
  let d := fun y => fderiv ℝ (Function.uncurry f) y (0,1)
  have hd : AnalyticAt ℝ d (p,z) :=
    ((ContinuousLinearMap.apply ℝ ℂ ((0:P),(1:ℂ))).analyticAt _).comp h.joint.fderiv
  refine ⟨hd.congr ?_,h.2.mono fun _ hy => hy.deriv⟩
  filter_upwards [h.near] with ⟨x,w⟩ hw
  have h₁ := hw.joint.differentiableAt.hasFDerivAt.comp w (hasFDerivAt_prodMk_right x w)
  have h₂ := hw.slice.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have h₃ := DFunLike.congr_fun (h₁.unique h₂) 1
  simpa [d,Function.uncurry] using h₃

theorem iterated (h : HolomorphicFamily f p z) (j : ℕ) :
    HolomorphicFamily (fun x => iteratedDeriv j (f x)) p z := by
  induction j with
  | zero => simpa
  | succ j ih => simpa only [iteratedDeriv_succ] using ih.deriv_state

theorem taylor (h : HolomorphicFamily f p z) (j : ℕ) :
    AnalyticAt ℝ (fun x => tay (f x) z j) p :=
  (h.iterated j).joint.curry_left.div analyticAt_const (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))

end HolomorphicFamily

theorem inverse_family (v : Cubics) : HolomorphicFamily (fun u => I (pair u)) v 0 := by
  obtain ⟨ha,he⟩ := joint_inverse (v := (v,0)) (backward_zero _ _)
  exact ⟨ha,he.mono fun _ h => analytic_I h⟩

theorem direct_family (v : Cubics) : HolomorphicFamily (fun u => DC (pair u)) v 0 := by
  obtain ⟨ha,he⟩ := joint_direct (v := (v,0)) (zero_mem _ _)
  exact ⟨ha,he.mono fun _ h => analytic_deflated h⟩

end
end SmalePugh.Proof
end

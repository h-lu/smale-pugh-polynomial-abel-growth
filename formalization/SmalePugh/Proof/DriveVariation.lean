module

public import SmalePugh.Proof.RootDrive
import Mathlib.Tactic.Linarith

/-!
# Continuous dependence at each fixed regularization scale
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Gaps
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Scalar Real Polynomial Kinetics

variable {α : Type} {l : Filter α} {δ h τ c r t : ℝ} {R : α → ℝ}
  {d : Drive} {D : α → Drive}

theorem floor_limit {f g : α → ℝ} (hf : Tendsto f l (𝓝 τ)) (hg : Tendsto g l (𝓝 r)) :
    Tendsto (fun i => floorRoot (f i) (g i)) l (𝓝 (floorRoot τ r)) :=
  (hg.max (hf.pow 2)).sqrt

namespace Drive
structure Varies (l : Filter α) (D : α → Drive) (d : Drive) : Prop where
  F : LocalLimit l (fun i => (D i).F.eval) d.F.eval
  A : LocalLimit l (fun i => (D i).A.eval) d.A.eval
  B : LocalLimit l (fun i => (D i).B.eval) d.B.eval

theorem Varies.rhs_limit (hh : Varies l D d) (h τ t y : ℝ) :
    Tendsto (fun z : α × ℝ × ℝ => (D z.1).rhs h τ z.2.1 z.2.2)
      (l ×ˢ 𝓝 (t,y)) (𝓝 (d.rhs h τ t y)) := by
  have ht : Tendsto (fun u : α × ℝ × ℝ => (u.1,u.2.1)) (l ×ˢ 𝓝 (t,y)) (l ×ˢ 𝓝 t) :=
    tendsto_fst.prodMk (continuous_fst.continuousAt.tendsto.comp tendsto_snd)
  have hy : Tendsto (fun u : α × ℝ × ℝ => u.2.2) (l ×ˢ 𝓝 (t,y)) (𝓝 y) :=
    continuous_snd.continuousAt.tendsto.comp tendsto_snd
  exact ((hh.A t).comp ht).add (((hh.B t).comp ht).mul (floor_limit tendsto_const_nhds
    (((hh.F t).comp ht).add (hy.const_mul (2*h)))))

theorem Varies.limit (hh : Varies l D d) (hδ : 0 < δ) (hτ : 0 < τ) (h : ℝ)
    (hc : c ∈ unitSeg) (ht : t ∈ unitSeg) (hr : Tendsto R l (𝓝 r)) :
    Tendsto (fun i => (D i).Y δ h τ c (R i) t) l (𝓝 (d.Y δ h τ c r t)) := by
  refine shot_limit (d.ok h hδ hτ) hc ht (G := fun i => (D i).field δ h τ)
    (Eventually.of_forall fun i => (D i).ok h hδ hτ) hr ?_
  intro ε hε
  have hh' : ∀ᶠ i in l, ∀ z ∈ unitSeg ×ˢ Metric.closedBall (0:ℝ) δ⁻¹,
      |(D i).rhs h τ z.1 z.2 - d.rhs h τ z.1 z.2| < ε := by
    apply filter_uniform (isCompact_Icc.prod (isCompact_closedBall _ _))
    intro z _
    have ha := ((hh.rhs_limit h τ z.1 z.2).sub
      (((d.rhs_cont h τ).tendsto z).comp tendsto_snd)).abs
    simp only [Function.uncurry,sub_self,abs_zero] at ha
    exact ha.eventually (gt_mem_nhds hε)
  exact hh'.mono fun i hi u hu y => hi (_,_) ⟨hu,clip_mem (inv_nonneg.mpr hδ.le)
    (fun _ => 0) u y⟩

end Drive

end
end SmalePugh.Proof.Gaps
end

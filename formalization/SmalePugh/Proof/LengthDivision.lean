module

public import SmalePugh.Proof.CenterFamily
import Mathlib.Tactic.Linarith

/-!
# Removing the length factor on the full chart, including its zero face
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Cub
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Polynomial

open scoped ContDiff
theorem chart_family (x : Chart) : HolomorphicFamily (fun y : Chart => I y.data) x 0 := by
  simp only [chart_data]
  exact (inverse_family (columns x)).comp (u := columns) (smooth_columns.contDiffAt.analyticAt)

theorem adapt_family (x : Adapt) : HolomorphicFamily (fun y : Adapt => I y.pair) x 0 := by
  simp only [adapt_data]
  exact (inverse_family (acols x)).comp (u := acols) (smooth_acols.contDiffAt.analyticAt)

abbrev Layers := Chart × ℝ × ℝ

def lay (y : Layers × ℝ) : Chart := slice y.1.1 y.2 y.1.2.1 y.1.2.2

theorem smooth_lay : ContDiff ℝ ω lay := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [lay,slice] <;> fun_prop

def onSlice (y : Layers × ℝ) := I (lay y).data

theorem slice_family (y : Layers × ℝ) : HolomorphicFamily onSlice y 0 :=
  (chart_family (lay y)).comp (u := lay) smooth_lay.contDiffAt.analyticAt

theorem length_zero (p : Layers) :
    ∀ᶠ y : Layers × ℂ in 𝓝 (p,0), onSlice (y.1,0) y.2 = 0 := by
  refine center_family (F := fun x => (lay (x,0)).data)
    ((slice_family (p,0)).comp (u := fun x => (x,0)) (analyticAt_id.prod analyticAt_const)) ?_
  exact fun x => odd_center _ rfl rfl rfl

def cut (y : Layers) := afterLength y.1 y.2.1 y.2.2

theorem cut_family (p : Layers) : HolomorphicFamily cut p 0 :=
  (holomorphic_paramDivide (slice_family (p,p.1 2)) (slice_family (p,0)) (length_zero p)).comp
    (u := fun y : Layers => (y,y.1 2)) (by apply ContDiffAt.analyticAt; fun_prop)

theorem cut_spec (p : Layers) :
    ∀ᶠ y : Layers × ℂ in 𝓝 (p,0), (y.1.1 2 : ℂ)*cut y.1 y.2 = onSlice (y.1,y.1.1 2) y.2 :=
  (length_zero p).mono fun _ h => paramDivide_spec h _

theorem cut_zero (x : Chart) :
    ∀ᶠ y : Chart × ℂ in 𝓝 (x,0), cut (y.1,0,0) y.2 = 0 := by
  have hv : ∀ᶠ y : (Chart × ℝ) × ℂ in 𝓝 ((x,x 2),0),
      onSlice ((y.1.1,0,0),y.1.2) y.2 = 0 := by
    refine center_family (p := (x,x 2)) (F := fun p => (slice p.1 p.2 0 0).data)
      ((slice_family ((x,0,0),x 2)).comp (q := (x,x 2)) (u := fun p : Chart × ℝ => ((p.1,(0:ℝ),(0:ℝ)),p.2))
        (by apply ContDiffAt.analyticAt; fun_prop)) ?_
    exact fun p => slice_center p.1 p.2
  have hh : Continuous (fun y : Chart × ℂ => ((y.1,y.1 2),y.2)) := by fun_prop
  filter_upwards [(hh.tendsto (x,0)).eventually hv.eventually_nhds] with ⟨u,w⟩ hu
  refine paramDivide_zero (f := onSlice) (p := (u,0,0)) (s := u 2) (z := w) ?_
  have hh' : Continuous (fun t : ℝ => ((u,t),w)) := by fun_prop
  exact (hh'.tendsto (u 2)).eventually hu

end
end SmalePugh.Proof.Cub
end

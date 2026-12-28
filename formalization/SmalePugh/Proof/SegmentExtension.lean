module

public import SmalePugh.Proof.CorrectionLaw
import Mathlib.Tactic.Linarith

/-!
# Extension by the limiting function off the unit interval
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Gaps
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Kinetics

def extendBy (x y : ℝ → ℝ) (t : ℝ) := if t ∈ unitSeg then x t else y t

theorem extend_eq {t : ℝ} {x y : ℝ → ℝ} (ht : t ∈ unitSeg) : extendBy x y t = x t :=
  ite_eq_left ht

theorem extend_global {α : Type} {l : Filter α} {X : α → ℝ → ℝ} {x : ℝ → ℝ}
    (hx : TendstoUniformlyOn X x l unitSeg) :
    TendstoUniformlyOn (fun i => extendBy (X i) x) x l univ := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε he
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hx ε he] with i hi t _
  unfold extendBy
  split
  · exact hi _ (by assumption)
  rwa [dist_self]

theorem extend_local {α : Type} {l : Filter α} {X : α → ℝ → ℝ} {x : ℝ → ℝ}
    (hx : TendstoUniformlyOn X x l unitSeg) (hc : Continuous x) :
    LocalLimit l (fun i => extendBy (X i) x) x :=
  fun t => uniform_along (extend_global hx) hc.continuousOn tendsto_fst tendsto_snd
    (mem_univ t) (Eventually.of_forall fun _ => trivial)

theorem extend_deriv {F : Scalar.RHS} {x : ℝ → ℝ} (y : ℝ → ℝ)
    (h : Derives x (fun t => F t (x t)) unitSeg) :
    Derives (extendBy x y) (fun t => F t (extendBy x y t)) unitSeg := by
  intro t ht
  simp only [extend_eq ht]
  exact (h t ht).congr (fun _ hu => extend_eq hu) (extend_eq ht)

end
end SmalePugh.Proof.Gaps
end

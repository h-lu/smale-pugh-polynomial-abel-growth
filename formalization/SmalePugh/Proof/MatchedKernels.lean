module

public import SmalePugh.Proof.MatchVariation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# The regular kernel triple from the divided matching functions
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Match
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open scoped unitInterval ContDiff
open Polynomial


open Cubic.Kernels PF

theorem extend_edge {f g : ℝ → ℝ}
    (hf : ContinuousAt f 0) (hg : ContinuousAt g 0)
    (he : ∀ t : ℝ, 0 < t → f t = g t) {y : ℝ} (hy : 0 ≤ y) : f y = g y := by
  rcases hy.eq_or_lt with e|e
  · subst y
    exact tendsto_nhds_unique_of_eventuallyEq (hf.continuousWithinAt (s := Ioi 0))
      hg.continuousWithinAt (by filter_upwards [self_mem_nhdsWithin] with t ht using he t ht)
  exact he y e

variable {k y : ℝ} {K : ℝ → Vec} (S : Shots k)

theorem Shots.outer (v : Dir) (hy : 0 ≤ y) :
    S.divided (pin v) y = 2*k*v.1 + level v.2 y :=
  extend_edge (S.divided_analytic v le_rfl).curry_right.continuousAt
    (continuousAt_const.add (level_cont (numer v.2)).continuousAt)
      (fun _ h => S.limit v h) hy

theorem Shots.radical (v : Dir) (hy : 0 < y) :
    S.reduced (pin v) y = raw (numer v.2) y := by
  have he : S.divided (pin v) =ᶠ[𝓝 y] (fun t => 2*k*v.1 + F (numer v.2) t) := by
    filter_upwards [lt_mem_nhds hy] with t ht using S.limit v ht
  have hd := he.deriv_eq.trans ((level_deriv (numer v.2) hy).const_add (2*k*v.1)).deriv
  rw [S.reduced_eq (S.flat_divided v).self_of_nhds] at hd
  exact mul_left_cancel₀ hy.ne' hd

def unitDir (i : Idx) : Dir := (0,fun j => if j = i then 1 else 0)

theorem unit_numer (i : Idx) : numer (unitDir i).2 = basis i := by
  fin_cases i <;> simp [unitDir,numer,basis]

def Shots.kernel (y : ℝ) (i : Idx) := S.reduced (pin (unitDir i)) y

theorem Shots.regular : Regular S.kernel :=
  ⟨fun _ hy i => (S.reduced_analytic (unitDir i) hy).curry_right,
    fun _ hy i => by rw [Shots.kernel,S.radical _ hy,unit_numer]⟩

theorem Shots.critical (hK : Regular K) (v : Dir) (hy : 0 ≤ y) :
    S.reduced (pin v) y = combo K v.2 y :=
  extend_edge (S.reduced_analytic v le_rfl).curry_right.continuousAt
    (hK.combo_analytic v.2 _ (mem_Ici.mpr le_rfl)).continuousAt
    (fun _ ht => (S.radical v ht).trans (raw_combo hK v.2 ht)) hy

end
end SmalePugh.Proof.Match
end

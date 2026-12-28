module

public import SmalePugh.Proof.SecondReferences
public import SmalePugh.Proof.SquaredLayers
import Mathlib.Tactic.Linarith

/-!
# Alternating brackets on the two sides of the same rational pair
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Second
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Kinetics Generic Gaps Nodes Polynomial Real

namespace Matched
variable {g : Polynomial ℝ} {n q m : ℕ} {d : Design g n q m} (a : Matched d)

theorem layers (i : Bool) :
    Layers pointFilter id d.s (direction g d.s) d.p.Q i
      (fun δ => Generic.speed (a.pair δ) (sgn i) (δ^(2*q+1)))
      (fun δ => height (a.ref i δ) (δ^(2*q+1))) := by
  have hp : ∀ᶠ δ in pointFilter, 0 < δ := self_mem_nhdsWithin
  have hh := d.p.length
  refine layers_of_squares d.p i d.across (W := fun δ => δ^q)
    (hp.mono fun _ h => pow_pos h _) (hp.mono fun _ h => pow_pos h _)
    (a.both i) (G := numer g (sgn i) q) ?_ (a.ref_far i) ?_ (a.ref_local i) (a.ref_inactive i)
    ?_ (a.ref_limit i) ?_ ?_
  · intro δ t
    simp only [numer,pair,quadratic,RationalPair,eval_mul,eval_C]
    ring
  · intro j v
    have ht := ((g.continuous.tendsto _).comp
      (read_limit (l := pointFilter) (δ := id) tendsto_id (d.s.x (i,j)) v)).const_mul (-2*sgn i)
    refine ht.congr' ?_
    filter_upwards [pos_param v] with z hz
    simp only [Function.comp_apply,numer,id_eq,pow_succ]
    field_simp
  · intro j v
    have ht := ((g.continuous.tendsto _).comp
      (read_limit (l := pointFilter) (δ := id) tendsto_id (d.s.x (!i,j)) v)).const_mul (-2*sgn i)
    have he := ((small_param v).pow (q+1)).mul ht
    rw [zero_pow (by omega),zero_mul] at he
    refine he.congr' ?_
    filter_upwards [pos_param v] with z hz
    simp only [Function.comp_apply,numer,id_eq,pow_succ,two_mul q,pow_add]
    field_simp
  · exact fun _ ht hn => sq_pos_of_pos (d.b.positive_H ht hn)
  intro t
  have hh' := ((small_param t).pow (2*q)).mul
    (((g.continuous.tendsto _).comp (local_time t)).const_mul (-2*sgn i))
  rw [zero_pow (by omega),zero_mul] at hh'
  exact hh'

def shrunk (δ : ℝ) := shrink (a.P δ) (δ^(2*q))

def target (i : Bool) (δ : ℝ) :=
  if i then lower (Generic.base (a.shrunk δ)) else outer (-1) 0

theorem ready (i : Bool) :
    Ready pointFilter (fun δ => RationalPair g (a.shrunk δ))
      (fun δ => kernelField false (Generic.speed (a.pair δ) (sgn i) (δ^(2*q+1)))
        (height (a.ref i δ) (δ^(2*q+1))))
      (fun δ t z => δ^(2*q)*secondX (a.ref i δ) (δ^(2*q+1)) (sgn i) t z)
      (-sgn i) (a.target i) := by
  have hp : ∀ᶠ δ in pointFilter, 0 < δ := self_mem_nhdsWithin
  constructor
  · filter_upwards [hp,a.both i] with δ hδ hh
    exact ⟨quadratic_chart (pow_pos hδ _) (pow_pos hδ _) (sgn_mem _) hh,by cases i <;> rfl⟩
  intro M
  filter_upwards [hp,a.positive,a.minus] with δ hδ hh h₀ z hz
  cases i
  · exact quadratic_negative (pow_pos hδ _) (h₀.nonneg _ (left_mem_Icc.mpr zero_le_one))
      (pow_pos hδ _) hz.1
  exact quadratic_lower (pow_pos hδ _) (pow_pos hδ _) hh hz.1

theorem patterns :
    ∀ᶠ δ in pointFilter, PositiveLoop (a.shrunk δ) ∧
      Pattern (RationalPair g (a.shrunk δ)) (lower (Generic.base (a.shrunk δ))) (2^n-1) ∧
      Pattern (RationalPair g (a.shrunk δ)) (outer (-1) 0) (2^n-1) := by
  have h (i : Bool) := (a.layers i).pattern d.p.alt (a.ready i)
  filter_upwards [a.positive,h true,h false,self_mem_nhdsWithin] with δ hp h₁ h₂ hd
  exact ⟨shrink_positive (pow_pos (show 0 < δ from hd) _) hp,h₁,h₂⟩
end Matched

end
end SmalePugh.Proof.Second
end

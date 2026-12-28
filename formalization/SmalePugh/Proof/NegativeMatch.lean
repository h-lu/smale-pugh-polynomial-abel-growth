module

public import SmalePugh.Proof.NegativeShot
import Mathlib.Tactic.Linarith

/-!
# An exact negative reference through both prescribed sites and both endpoints
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Second
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Kinetics Generic Gaps Nodes Polynomial Real

namespace Design
variable {g : Polynomial ℝ} {n q m : ℕ} (d : Design g n q m)

def origin : Option Bool → ℝ
  | none => 1
  | some j => d.s.x (false,j)

def datum : Option Bool → ℝ
  | none => 0
  | some j => (d.Q (false,j)).eval 0 ^ 2 / 2

def aim (δ : ℝ) (v : Knobs) (i : Option Bool) :=
  d.b.ideal v (d.origin i) + v i + δ^(2*q+2)*d.datum i

def residual (δ : ℝ) (v : Knobs) : Knobs := fun i =>
  d.shoot δ v (d.origin i) (d.aim δ v i) 0 + d.b.a

theorem origin_mem (i : Option Bool) : d.origin i ∈ unitSeg := by
  cases i
  · exact right_mem_Icc.mpr zero_le_one
  exact Ioo_subset_Icc_self (d.s.inside _)

theorem aim_none (δ : ℝ) (v : Knobs) : d.aim δ v none = -d.b.a := by
  simp only [aim,origin,datum,Background.ideal,d.b.mass_one,mul_zero,add_zero]
  ring

theorem aim_cont (δ : ℝ) (i : Option Bool) : Continuous (fun v => d.aim δ v i) := by
  simp only [aim,Background.ideal,d.b.mass_H]
  fun_prop

theorem residual_cont :
    ∀ᶠ z : ℝ × Knobs in pointFilter ×ˢ 𝓝 (0:Knobs), ContinuousAt (d.residual z.1) z.2 := by
  filter_upwards [tendsto_fst.eventually self_mem_nhdsWithin,
    tendsto_snd.eventually d.b.admissible] with z hz h
  apply continuousAt_pi.mpr
  intro i
  exact (d.fixed_limit hz tendsto_id h.2 (d.origin_mem i) ((d.aim_cont z.1 i).tendsto z.2)).add_const _

theorem residual_limit :
    ∀ᶠ v in 𝓝 (0:Knobs), Tendsto (Function.uncurry d.residual)
      (pointFilter ×ˢ 𝓝 v) (𝓝 (v-0)) := by
  filter_upwards [d.b.admissible] with v hv
  rw [sub_zero,tendsto_pi_nhds]
  intro i
  have hi : Tendsto (fun z : ℝ × Knobs => d.aim z.1 z.2 i)
      (pointFilter ×ˢ 𝓝 v) (𝓝 (d.b.ideal v (d.origin i) + v i)) := by
    have hh : Continuous (fun z : ℝ × Knobs => d.aim z.1 z.2 i) := by
      simp only [aim,Background.ideal,d.b.mass_H]
      fun_prop
    have ht := (hh.tendsto (0,v)).mono_left (show pointFilter ×ˢ 𝓝 v ≤ 𝓝 ((0:ℝ),v) by
      rw [nhds_prod_eq]; exact prod_mono nhdsWithin_le_nhds le_rfl)
    simpa only [aim,zero_pow (by omega : 2*q+2 ≠ 0),zero_mul,add_zero] using ht
  have hh := ((d.shot_at tendsto_fst tendsto_snd hv.1 hv.2 (d.origin_mem i) hi).tendsto_at
    (left_mem_Icc.mpr zero_le_one)).add_const d.b.a
  simp only [d.b.ideal_start] at hh
  rw [show -d.b.a + v i + d.b.a = v i by ring] at hh
  exact hh

theorem match_shots :
    ∃ p : ℝ → Knobs, Tendsto p pointFilter (𝓝 0) ∧
      ∀ᶠ δ in pointFilter, ∀ i, d.main δ (p δ) (d.origin i) = d.aim δ (p δ) i := by
  obtain ⟨p,hp,he⟩ := Cube.local_zero d.residual_cont d.residual_limit
  refine ⟨p,hp,?_⟩
  filter_upwards [he,self_mem_nhdsWithin] with δ hδ hd i
  have h₀ : 0 < δ := hd
  apply shot_agree ((d.drive δ (p δ)).ok (δ^(2*q)) h₀ (pow_pos h₀ (2*q+2)))
    (left_mem_Icc.mpr zero_le_one) (d.origin_mem i)
  exact eq_neg_of_add_eq_zero_left (congrFun hδ i)
end Design

end
end SmalePugh.Proof.Second
end

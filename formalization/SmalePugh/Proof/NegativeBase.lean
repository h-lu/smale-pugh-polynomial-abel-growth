module

public import SmalePugh.Proof.NegativeTails
import Mathlib.Tactic.Linarith

/-!
# The positive rational graph at the sites used by the negative branch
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

theorem P_down_local (j : Bool) :
    let c := d.s.x (false,j)
    LocalLimit pointFilter (fun δ v => (a.P δ).eval (readAt c δ v) / δ^q)
      (fun _ => d.b.R 0 j) := by
  have ht : Tendsto id pointFilter (𝓝 0) := tendsto_id.mono_right nhdsWithin_le_nhds
  have hw : ∀ᶠ δ in pointFilter, 0 < δ^(3*q+2) :=
    (show ∀ᶠ δ in pointFilter, 0 < δ from self_mem_nhdsWithin).mono fun _ h => pow_pos h _
  have he := a.E_ratio (Z := fun δ => δ^q) (δ := id) (r := id) (j := j) (a.down j).near hw
    (pow_ratio ht (by omega : q < 3*q+2))
  dsimp only
  intro v
  have hh := (he v).add (a.centered j tendsto_id ht v)
  simp only [mul_zero,zero_add] at hh
  exact hh.congr fun z => by simp only [E,center,id,← add_div,sub_add_cancel]

theorem P_down_far (j : Bool) {α : Type} {u : Ultrafilter α} {δ r : α → ℝ}
    (ho : Outer u δ r) :
    ∃ x : ℝ, 0 < x ∧ Tendsto
      (fun i => (a.P (δ i)).eval (d.s.x (false,j)+r i)/combined q m (δ i) (r i)) u (𝓝 x) := by
  obtain ⟨z,hz,h₁,h₂,_⟩ := negative_ratios q m ho
  obtain ⟨f,hf,he⟩ := (a.down j).far ho
  have hw := (outer_facts ho).mono fun i hi => (scales_pos q m hi.1 hi.2).1
  have hh := local_at_one (a.E_ratio (j := j) he hw h₁)
  have ha := (local_at_one (a.centered j ho.small ho.near)).mul h₂
  refine ⟨_,interpolate_pos hz hf (d.b.R_pos j),?_⟩
  rw [mul_comm z,mul_comm (1-z)]
  refine (hh.add ha).congr' ?_
  filter_upwards [outer_facts ho] with i hi
  simp only [E,center,readAt,mul_one,div_mul_div_cancel₀ (pow_pos hi.1 q).ne',
    ← add_div,sub_add_cancel]

theorem P_down_positive (j : Bool) :
    ∀ᶠ z in approach (d.s.x (false,j)), 0 < (a.P z.1).eval z.2 := by
  let c := d.s.x (false,j)
  apply split_zoom (P := fun δ t => 0 < (a.P δ).eval t)
  · have he : ∀ᶠ z in extreme c, 0 < (a.P z.1).eval (c+(z.2-c)) := by
      apply extreme_test (P := fun δ r => 0 < (a.P δ).eval (c+r))
      intro u δ r ho
      obtain ⟨x,hx,hh⟩ := a.P_down_far j ho
      filter_upwards [hh.eventually (lt_mem_nhds hx),outer_facts ho] with i hi hn
      exact (div_pos_iff_of_pos_right (scales_pos q m hn.1 hn.2).2.1).mp hi
    simpa only [c,add_sub_cancel] using he
  intro v
  filter_upwards [(a.P_down_local j v).eventually (lt_mem_nhds (d.b.R_pos j)),
    pos_param v] with z hz hd
  exact (div_pos_iff_of_pos_right (pow_pos hd q)).mp hz

theorem squares_down (j : Bool) :
    LocalLimit pointFilter
      (fun δ => rescaled (squares (a.P δ)) (d.s.x (false,j)) δ (δ^q))
      (fun _ => (d.b.R 0 j)^2) := by
  intro v
  simpa only [squares,rescaled,div_pow] using! (a.P_down_local j v).pow 2

theorem squares_down_far (j : Bool) :
    Beyond (d.s.x (false,j)) (fun δ => δ^(2*q+2)) (numer g 1 q)
      (fun δ => squares (a.P δ)) := by
  apply beyond_of_limit
  intro α u δ r ho
  obtain ⟨x,hx,hp⟩ := a.P_down_far j ho
  have hl := d.p.length
  have hb : ∀ᶠ i in (u : Filter α), bulk (2*q+1) q (δ i) (r i) ≤ combined q m (δ i) (r i) := by
    filter_upwards [outer_facts ho] with i hi
    have h := scales_pos q m hi.1 hi.2
    refine (bulk_bound m d.p.even hi.1 hi.2).trans ((sq_le_sq₀ h.2.2.le h.2.1.le).mp ?_)
    rw [height_sq _ _ hi.1 hi.2,sq]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (pow_pos hi.1 q).le) h.2.1.le
  refine ⟨fun i => combined q m (δ i) (r i),x^2,sq_pos_of_pos hx,
    (outer_facts ho).mono fun _ h => (scales_pos q m h.1 h.2).2.1,
    floor_decay ho.small (outer_constant ho d.p.even d.qpos hb),?_,?_⟩
  · simpa only [squares,div_pow] using! hp.pow 2
  exact speed_small (F := fun t => -2*1*g.eval t) (by fun_prop) ho d.p.even (by omega) hb
end Matched

end
end SmalePugh.Proof.Second
end

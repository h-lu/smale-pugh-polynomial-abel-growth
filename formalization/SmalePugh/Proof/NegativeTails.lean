module

public import SmalePugh.Proof.NegativeScales
import Mathlib.Tactic.Linarith

/-!
# Lower bounds on both tails of the matched negative profile
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Second
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Kinetics Generic Gaps Nodes Polynomial Real

def numer (g : Polynomial ℝ) (σ : ℝ) (q : ℕ) (δ t : ℝ) := δ^(2*q)*(-2*σ*g.eval t)

namespace Matched
variable {g : Polynomial ℝ} {n q m : ℕ} {d : Design g n q m} (a : Matched d)

variable {α : Type} {u : Ultrafilter α} {δ r : α → ℝ}

theorem far_profile (j : Bool) (ho : Outer u δ r) :
    let c := d.s.x (false,j)
    let W := fun i => heightScale q m (δ i) (r i)
    ∃ f : ℝ → ℝ, 0 < f 1 ∧ LocalLimit (u : Filter α)
      (fun i => rescaled (a.U (δ i)) c (r i) (W i)) f := by
  let c := d.s.x (false,j)
  let w := fun i => excessSize q m (δ i) (r i)
  let W := fun i => heightScale q m (δ i) (r i)
  let Z := fun i => combined q m (δ i) (r i)
  obtain ⟨z,hz,h₁,h₂,h₃⟩ := negative_ratios q m ho
  obtain ⟨f,hf,hp⟩ := (a.down j).far ho
  have h₀ := outer_facts ho
  have hl := d.p.length
  have hR := d.b.R_pos j
  have hw : ∀ᶠ i in (u : Filter α), 0 < w i := h₀.mono fun _ h => (scales_pos q m h.1 h.2).1
  have hW : ∀ᶠ i in (u : Filter α), 0 < W i := h₀.mono fun _ h => (scales_pos q m h.1 h.2).2.2
  have hs : ∀ᶠ i in (u : Filter α), W i^2 = w i*Z i :=
    h₀.mono fun _ h => height_sq q m h.1 h.2
  have hb := h₀.mono fun _ h => bulk_bound m d.p.even h.1 h.2
  have hx := outer_constant ho d.p.even d.qpos hb
  have ht := floor_decay ho.small hx
  have hJ := a.template_limit ho.small ho.near hw (j := j) hp h₁ h₂ hs hx
  have hM := a.move j ho.small ho.near hW ht (u := fun _ => 0) rfl
    (fun t => hasDerivAt_const t 0)
  have hB := Bscale_limit (g := g) (c := c) (δ := δ) (q := q) (W := W) ho.near
    (outer_linear ho d.p.even (by omega) hb)
  simp only [mul_zero,zero_mul] at hB
  have hE := a.E_ratio (Z := W) (j := j) hp hw h₃
  dsimp only
  refine ⟨fun v => f v * (2*(d.b.R 0 j*(1-z)) + f v*z),?_,hM.quiet ?_ ?_ hB⟩
  · refine mul_pos hf ?_
    rw [mul_comm (f 1),add_comm]
    have he := interpolate_pos hz hf (mul_pos (by norm_num : (0:ℝ) < 2) hR)
    linarith
  · simpa only [add_zero,zero_pow (by decide : 2 ≠ 0),zero_mul,zero_add] using! hJ
  intro v
  simpa only [zero_mul,sub_zero] using! ((hB v).mul (hE v))

theorem far_beyond (j : Bool) (σ : ℝ) :
    Beyond (d.s.x (false,j)) (fun δ => δ^(2*q+2)) (numer g σ q) a.U := by
  apply beyond_of_limit
  intro α u δ r ho
  obtain ⟨f,hf,hp⟩ := a.far_profile j ho
  have hl := d.p.length
  have hb := (outer_facts ho).mono fun _ h => bulk_bound m d.p.even h.1 h.2
  refine ⟨fun i => heightScale q m (δ i) (r i),f 1,hf,
    (outer_facts ho).mono fun _ h => (scales_pos q m h.1 h.2).2.2,
    floor_decay ho.small (outer_constant ho d.p.even d.qpos hb),?_,?_⟩
  · simpa only [rescaled,readAt,mul_one] using local_at_one hp
  exact speed_small (F := fun t => -2*σ*g.eval t) (by fun_prop) ho d.p.even (by omega) hb

theorem down_clear (j : Bool) :
    Clear (d.s.x (false,j)) (fun δ => δ^(2*q+2)) a.U :=
  (a.far_beyond j (-1)).clear (W := fun δ => δ^(2*q+1))
    (pow_ratio (tendsto_id.mono_right nhdsWithin_le_nhds) (by omega : 2*q+1 < 2*q+2))
    (a.near_profile j) (fun _ => sq_pos_of_pos (d.Qpos _ _))
end Matched

end
end SmalePugh.Proof.Second
end

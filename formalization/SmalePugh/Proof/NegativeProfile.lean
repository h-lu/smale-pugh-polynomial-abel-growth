module

public import SmalePugh.Proof.TwoScaleLimit
import Mathlib.Tactic.Linarith

/-!
# Recovery of the prescribed squared profile at each negative site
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

theorem near_template (j : Bool) :
    let c := d.s.x (false,j)
    let Q := d.Q (false,j)
    LocalLimit pointFilter
      (fun δ v => rescaled (a.template j δ) c δ (δ^(2*q+1)) v + (impulse Q (g.eval c)).eval v)
      (fun v => Q.eval v ^ 2) := by
  let c := d.s.x (false,j)
  let Q := d.Q (false,j)
  let w := fun δ : ℝ => δ^(3*q+2)
  let Z := fun δ : ℝ => δ^q
  let W := fun δ : ℝ => δ^(2*q+1)
  have hs : Tendsto id pointFilter (𝓝 0) := tendsto_id.mono_right nhdsWithin_le_nhds
  have ho : ∀ᶠ δ in pointFilter, 0 < δ := self_mem_nhdsWithin
  have hw : ∀ᶠ δ in pointFilter, 0 < w δ := ho.mono fun _ h => pow_pos h _
  have hz : Tendsto (fun δ => w δ/Z δ) pointFilter (𝓝 0) :=
    pow_ratio hs (by omega : q < 3*q+2)
  have hy : Tendsto (fun δ => δ^q/Z δ) pointFilter (𝓝 1) :=
    tendsto_const_nhds.congr' (ho.mono fun _ h => (div_self (pow_pos h q).ne').symm)
  have hx : Tendsto (fun δ => δ^(2*q+1)/W δ) pointFilter (𝓝 1) :=
    tendsto_const_nhds.congr' (ho.mono fun _ h => (div_self (pow_pos h (2*q+1)).ne').symm)
  have he : ∀ᶠ δ in pointFilter, W δ^2 = w δ*Z δ := by
    refine Eventually.of_forall fun δ => ?_
    unfold W w Z
    ring
  have ht := a.template_limit tendsto_id hs hw ((a.down j).near) hz hy he hx
  dsimp only
  intro v
  have hv := (ht v).add (((impulse Q (g.eval c)).continuous.tendsto v).comp (local_time v))
  convert hv using 2 <;> try rfl
  have hr := d.b.R_pos j
  simp only [Q,c,excess_eval,mul_zero,add_zero,one_pow,one_mul,mul_one]
  field_simp
  ring

theorem near_profile (j : Bool) :
    LocalLimit pointFilter (fun δ => rescaled (a.U δ) (d.s.x (false,j)) δ (δ^(2*q+1)))
      (fun v => (d.Q (false,j)).eval v ^ 2) := by
  let c := d.s.x (false,j)
  let Q := d.Q (false,j)
  have hs : Tendsto id pointFilter (𝓝 0) := tendsto_id.mono_right nhdsWithin_le_nhds
  have ho : ∀ᶠ δ in pointFilter, 0 < δ := self_mem_nhdsWithin
  have ht := a.move j (δ := id) tendsto_id hs (W := fun δ => δ^(2*q+1))
    (ho.mono fun _ h => pow_pos h _) (pow_ratio hs (by omega : 2*q+1 < 2*q+2))
    (impulse_zero Q (g.eval c)) (impulse_deriv Q (g.eval c))
  have hf : Tendsto (fun δ : ℝ => factor q δ δ (δ^(2*q+1))) pointFilter (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [ho] with δ hd
    unfold factor
    rw [pow_succ,mul_comm,div_self (by positivity)]
  have hb := Bscale_limit (g := g) (c := c) (δ := id) (W := fun δ => δ^(2*q+1)) hs hf
  have he := a.E_ratio (Z := fun δ : ℝ => δ^(2*q+1)) (δ := id) (r := id)
    (w := fun δ => δ^(3*q+2)) (j := j) (a.down j).near
    (ho.mono fun _ h => pow_pos h _) (pow_ratio hs (by omega : 2*q+1 < 3*q+2))
  refine ht.active Q.continuous (d.Qpos _) (a.near_template j) ?_ hb
  intro v
  have hh := ((hb v).mul (he v)).sub ((((Q.continuous.tendsto v).comp (local_time v))).const_mul
    (2*g.eval c))
  simpa only [mul_zero,zero_sub,mul_one] using! hh
end Matched

end
end SmalePugh.Proof.Second
end

module

public import SmalePugh.Proof.TransportBaseline
import Mathlib.Tactic.Linarith

/-!
# A two-scale factorization of the comparison curve at a negative site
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

variable {α : Type} {l : Filter α} {δ r W w Z : α → ℝ} {f : ℝ → ℝ}
    {z x y b : ℝ} {j : Bool}

theorem centered (j : Bool) (hδ : Tendsto δ l pointFilter) (hr : Tendsto r l (𝓝 0)) :
    LocalLimit l (fun i v => a.center j (δ i) (readAt (d.s.x (false,j)) (r i) v)/(δ i)^q)
      (fun _ => d.b.R 0 j) := by
  intro v
  apply baseline_limit g d.qpos (a.R_limit j) (hδ.comp tendsto_fst)
  simpa only [Function.comp_apply,readAt,zero_mul,add_zero] using
    (((hr.comp tendsto_fst).mul (tendsto_snd (g := 𝓝 v))).const_add (d.s.x (false,j)))

theorem E_ratio
    (he : LocalLimit l (fun i v => a.E j (δ i) (readAt (d.s.x (false,j)) (r i) v)/w i) f)
    (hw : ∀ᶠ i in l, 0 < w i) (hz : Tendsto (fun i => w i/Z i) l (𝓝 z)) :
    LocalLimit l (fun i v => a.E j (δ i) (readAt (d.s.x (false,j)) (r i) v)/Z i)
      (fun v => f v*z) := by
  intro v
  refine ((he v).mul (hz.comp tendsto_fst)).congr' ?_
  filter_upwards [tendsto_fst.eventually hw] with t ht
  simp only [Function.comp_apply]
  rw [div_mul_div_cancel₀ ht.ne']

theorem template_limit (hδ : Tendsto δ l pointFilter) (hr : Tendsto r l (𝓝 0))
    (hw : ∀ᶠ i in l, 0 < w i)
    (he : LocalLimit l (fun i v => a.E j (δ i) (readAt (d.s.x (false,j)) (r i) v)/w i) f)
    (hz : Tendsto (fun i => w i/Z i) l (𝓝 z))
    (hy : Tendsto (fun i => (δ i)^q/Z i) l (𝓝 y))
    (hW : ∀ᶠ i in l, W i^2 = w i*Z i)
    (hx : Tendsto (fun i => (δ i)^(2*q+1)/W i) l (𝓝 x)) :
    LocalLimit l (fun i => rescaled (a.template j (δ i)) (d.s.x (false,j)) (r i) (W i))
      (fun v => x^2*(d.Q (false,j)).eval 0 ^ 2 +
        f v * (2*(d.b.R 0 j*y) + f v*z)) := by
  intro v
  have h₁ := ((hx.comp (tendsto_fst (g := 𝓝 v))).pow 2).mul_const ((d.Q (false,j)).eval 0 ^ 2)
  have h₂ := (((a.centered j hδ hr v).mul (hy.comp tendsto_fst)).const_mul 2).add
    (a.E_ratio he hw hz v)
  refine (h₁.add ((he v).mul h₂)).congr' ?_
  filter_upwards [tendsto_fst.eventually (hδ.eventually (a.site_values j)),
    tendsto_fst.eventually hW,tendsto_fst.eventually (hδ.eventually self_mem_nhdsWithin)]
    with t ht hh hd
  have hd' : 0 < δ t.1 := hd
  simp only [Function.comp_apply,rescaled,template,ht,div_pow,hh]
  rw [div_mul_div_cancel₀ (pow_pos hd' q).ne']
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem Bscale_limit {c : ℝ} (hr : Tendsto r l (𝓝 0))
    (hf : Tendsto (fun i => factor q (δ i) (r i) (W i)) l (𝓝 b)) :
    LocalLimit l (fun i => Bscale g c q (δ i) (r i) (W i)) (fun _ => 2*b*g.eval c) := by
  intro v
  have h₁ : Tendsto (fun z : α × ℝ => readAt c (r z.1) z.2) (l ×ˢ 𝓝 v) (𝓝 c) := by
    simpa [readAt] using (((hr.comp tendsto_fst).mul tendsto_snd).const_add c)
  exact ((hf.comp tendsto_fst).const_mul 2).mul ((g.continuous.tendsto c).comp h₁)
end Matched

end
end SmalePugh.Proof.Second
end

module

public import SmalePugh.Proof.MatchedData
import Mathlib.Tactic.Linarith

/-!
# Local expansions after matching, including the subtracted primitive
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Second
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Kinetics Generic Gaps Nodes Polynomial Real

def baseline (g : Polynomial ℝ) (q : ℕ) (R : ℝ → ℝ) (c δ t : ℝ) :=
  δ^q*R δ - δ^(2*q)*(integratedAt g c).eval t

theorem baseline_limit {α : Type} {l : Filter α} {R : ℝ → ℝ} {q : ℕ} {c b : ℝ}
    (g : Polynomial ℝ) (hq : 0 < q) (hr : Tendsto R pointFilter (𝓝 b))
    {e u : α → ℝ} (hd : Tendsto e l pointFilter) (ht : Tendsto u l (𝓝 c)) :
    Tendsto (fun i => baseline g q R c (e i) (u i)/(e i)^q) l (𝓝 b) := by
  have hh := (hr.comp hd).sub (((small_power hq).comp hd).mul
    (((integratedAt g c).continuous.tendsto _).comp ht))
  rw [zero_mul,sub_zero] at hh
  refine hh.congr' ?_
  filter_upwards [hd.eventually self_mem_nhdsWithin] with i hi
  have hn : 0 < e i := hi
  simp only [Function.comp_apply,baseline,two_mul,pow_add]
  field_simp

namespace Matched
variable {g : Polynomial ℝ} {n q m : ℕ} {d : Design g n q m} (a : Matched d)

def E (j : Bool) (δ t : ℝ) :=
  (a.P δ).eval t - baseline g q (a.R j) (d.s.x (false,j)) δ t

theorem contact (i : Tag) : Contact (d.s.x i) m (fun δ => (a.P δ).eval)
    (fun δ => (d.V δ (a.v δ) i).eval) := by
  have hh := d.D_limit (a.limit.comp (tendsto_fst (g := 𝓝 (d.s.x i))))
    (local_time (d.s.x i))
  have ht : 0 < (d.D 0).eval (d.s.x i) := by
    simpa [Design.D] using d.b.pos _ (Ioo_subset_Icc_self (d.s.inside i))
  exact inserted_contact (D := fun δ => d.D (a.v δ)) (V := fun δ => d.V δ (a.v δ))
    d.s m i ht hh (d.V_limit (small_param _) (a.limit.comp tendsto_fst)
      tendsto_snd d.b.level_pos)

theorem up (j : Bool) : Patch (d.s.x (true,j)) m (2*q+1) q (d.Q (true,j)) 1
    (fun δ => (a.P δ).eval) := by
  refine ⟨by have := d.high; omega,d.Qdeg _,one_pos,d.p.even,d.Qlead _,d.qpos,
    fun _ => 1,tendsto_const_nhds,?_⟩
  simpa only [Design.V,ite_true,up_eval,mul_one] using a.contact (true,j)

theorem down (j : Bool) :
    Patch (d.s.x (false,j)) m (3*q+2) (2*q)
      (excess (d.Q (false,j)) (g.eval (d.s.x (false,j)))) (2*d.b.R 0 j)⁻¹ (a.E j) := by
  have hr := d.b.R_pos j
  have hq := d.p.length
  have he := excess_exact (d.Qdeg (false,j)) (by omega) (g.eval (d.s.x (false,j)))
  refine ⟨by have := d.high; omega,he.1,by positivity,even_two_mul _,?_,by omega,
    (fun δ => (2*a.R j δ)⁻¹),((a.R_limit j).const_mul 2).inv₀ (by positivity),?_⟩
  · rw [he.2]
    exact sq_pos_of_pos (d.Qlead _)
  apply (a.contact (false,j)).replace
  refine Eventually.of_forall fun δ t => ?_
  simp only [Design.V,Bool.false_eq_true,ite_false,down_eval,E,baseline,R]
  ring
end Matched

end
end SmalePugh.Proof.Second
end

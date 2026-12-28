module

public import SmalePugh.Proof.SecondDesign
import Mathlib.Tactic.Linarith

/-!
# Two limits of the assembled polynomial family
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

variable {α : Type} {l : Filter α} {δ x : α → ℝ} {p : α → Knobs} {v : Knobs} {t : ℝ}

theorem R_limit (hp : Tendsto p l (𝓝 v)) (j : Bool) :
    Tendsto (fun i => d.b.R (p i) j) l (𝓝 (d.b.R v j)) := (d.b.R_cont j).continuousAt.tendsto.comp hp

theorem D_limit (hp : Tendsto p l (𝓝 v)) (hx : Tendsto x l (𝓝 t)) :
    Tendsto (fun i => (d.D (p i)).eval (x i)) l (𝓝 ((d.D v).eval t)) :=
  (d.D_cont.tendsto _).comp (hp.prodMk_nhds hx)

theorem V_limit (hδ : Tendsto δ l (𝓝 0)) (hp : Tendsto p l (𝓝 v)) (hx : Tendsto x l (𝓝 t))
    (hr : ∀ j, 0 < d.b.level v j) (u : Tag) :
    Tendsto (fun i => (d.V (δ i) (p i) u).eval (x i)) l (𝓝 0) := by
  have hl := d.p.length
  by_cases h : u.1 = true
  · simp only [V,h,ite_true,up_eval,zoom]
    exact damped_eval hδ (hx.sub_const _) ((d.Qdeg u).trans_lt (by omega))
  have hg := (hδ.pow (2*q)).mul (((integratedAt g (d.s.x u)).continuous.tendsto _).comp hx)
  have he := damped_eval hδ (hx.sub_const (d.s.x u))
    ((excess_le (d.Qdeg u).le (by omega) (g.eval (d.s.x u))).trans_lt
      (by omega : 2*q < 3*q+2))
  have hn : 0 < d.b.R v u.2 := sqrt_pos_of_pos (hr u.2)
  have hb := (((hδ.pow q).mul (d.R_limit hp u.2)).sub hg).add
    (he.mul (((d.R_limit hp u.2).const_mul 2).inv₀ (by positivity)))
  rw [zero_pow (by omega : q ≠ 0),zero_pow (by omega : 2*q ≠ 0),
    zero_mul,zero_mul,zero_mul,sub_zero,add_zero] at hb
  refine hb.congr fun i => ?_
  simp only [Function.comp_apply,V,ite_eq_right h,down_eval,zoom]
  ring

theorem P_limit (hδ : Tendsto δ l (𝓝 0)) (hp : Tendsto p l (𝓝 v)) (hx : Tendsto x l (𝓝 t))
    (hr : ∀ j, 0 < d.b.level v j) :
    Tendsto (fun i => (d.P (δ i) (p i)).eval (x i)) l (𝓝 ((d.b.H v).eval t)) := by
  rw [Background.H,eval_mul]
  exact inserted_limit d.s m (V := fun i => d.V (δ i) (p i))
    (D := fun i => d.D (p i)) hx (d.D_limit hp hx) (d.V_limit hδ hp hx hr)

theorem V_fixed (e : ℝ) (hp : Tendsto p l (𝓝 v)) (hx : Tendsto x l (𝓝 t))
    (hr : ∀ j, 0 < d.b.level v j) (u : Tag) :
    Tendsto (fun i => (d.V e (p i) u).eval (x i)) l (𝓝 ((d.V e v u).eval t)) := by
  by_cases h : u.1 = true
  · simp only [V,h,ite_true]
    exact ((upJet _ _ _ _).continuous.tendsto _).comp hx
  simp only [V,ite_eq_right h,down_eval,zoom]
  have hn : 0 < d.b.R v u.2 := sqrt_pos_of_pos (hr u.2)
  exact (((d.R_limit hp u.2).const_mul _).sub
    ((((integratedAt _ _).continuous.tendsto _).comp hx).const_mul _)).add
      (((((d.R_limit hp u.2).const_mul 2).inv₀ (by positivity)).const_mul _).mul
        (((excess _ _).continuous.tendsto _).comp ((hx.sub_const _).div_const _)))

theorem P_fixed (e : ℝ) (hp : Tendsto p l (𝓝 v)) (hx : Tendsto x l (𝓝 t))
    (hr : ∀ j, 0 < d.b.level v j) :
    Tendsto (fun i => (d.P e (p i)).eval (x i)) l (𝓝 ((d.P e v).eval t)) := by
  simp only [P,insertAt,eval_add,eval_mul,eval_finsetSum]
  apply ((((baseShape d.s m).continuous.tendsto _).comp hx).mul (d.D_limit hp hx)).add
  exact tendsto_finsetSum _ fun j _ =>
    (((basis d.s m j).continuous.tendsto _).comp hx).mul (d.V_fixed e hp hx hr j)
end Design

end
end SmalePugh.Proof.Second
end

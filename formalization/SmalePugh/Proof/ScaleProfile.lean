module

public import SmalePugh.Proof.ScaleInsertion
import Mathlib.Tactic.Linarith

/-!
# Vanishing global error and exact local contact of the inserted polynomial
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Scales
open SmalePugh.Support
@[expose] public section


open Polynomial Nodes Kinetics Gaps Support.Growth Real

namespace Construction
variable (d : Construction)


variable {α : Type} {l : Filter α} {δ x : α → ℝ} {t : ℝ}

theorem V_small (hδ : Tendsto δ l (𝓝 0)) (hx : Tendsto x l (𝓝 t)) (i : Tag) :
    Tendsto (fun a => (d.V (δ a) i).eval (x a)) l (𝓝 0) := by
  simp only [V_eval,unitHeight,zoom]
  exact damped_eval hδ (hx.sub_const _) ((d.Qdeg _).trans_lt d.order_gt)

theorem V_first (hδ : Tendsto δ l pointFilter) (hx : Tendsto x l (𝓝 t)) (i : Tag) :
    Tendsto (fun a => (d.V (δ a) i).eval (x a) / d.θ (δ a)) l (𝓝 0) := by
  have hv := damped_eval (hδ.mono_right nhdsWithin_le_nhds) (hx.sub_const (d.b.s.x i))
    ((d.Qdeg i).trans_lt (Nat.lt_succ_self _))
  refine hv.congr' ?_
  filter_upwards [hδ.eventually self_mem_nhdsWithin] with a ha
  have hh := d.θ_pos (show 0 < δ a from ha)
  rw [V_eval,d.height_eq,d.η_eq,h,pow_succ,zoom]
  field_simp

theorem P_limit (hδ : Tendsto δ l (𝓝 0)) (hx : Tendsto x l (𝓝 t)) :
    Tendsto (fun a => (d.P (δ a)).eval (x a)) l (𝓝 (d.b.H.eval t)) := by
  rw [Shape.H,eval_mul]
  exact inserted_limit (D := fun _ => d.b.D) (V := fun a => d.V (δ a)) _ _ hx
    ((d.b.D.continuous.tendsto _).comp hx) (d.V_small hδ hx)

theorem P_first (hδ : Tendsto δ l pointFilter) (hx : Tendsto x l (𝓝 t)) :
    Tendsto (fun a => ((d.P (δ a)).eval (x a) - d.b.H.eval (x a)) / d.θ (δ a)) l (𝓝 0) := by
  simp only [P,insertAt,Shape.H,eval_add,add_sub_cancel_left,eval_finsetSum,
    eval_mul,Finset.sum_div,mul_div_assoc]
  rw [← Finset.sum_const_zero (s := Finset.univ (α := Tag))]
  exact tendsto_finsetSum _ fun i _ => by
    simpa only [mul_zero] using!
      (((basis d.b.s d.m i).continuous.tendsto t).comp hx).mul (d.V_first hδ hx i)

theorem patch (i : Tag) :
    Patch (d.b.s.x i) d.m d.order d.q (d.Q i) 1 (fun δ => (d.P δ).eval) := by
  have hv := d.b.posD (d.b.s.x i) (Ioo_subset_Icc_self (d.b.s.inside i))
  have hh := inserted_contact (D := fun _ => d.b.D) (V := d.V) d.b.s d.m i hv
    ((d.b.D.continuous.tendsto _).comp (local_time _))
    (d.V_small (small_param _) (local_time _))
  refine ⟨d.high,d.Qdeg i,one_pos,d.p.even,d.Qlead i,by have := d.qlarge; omega,
    fun _ => 1,tendsto_const_nhds,hh.replace ?_⟩
  exact Eventually.of_forall fun δ t => by rw [V_eval,mul_one]; rfl

theorem factor_site (i : Tag) :
    ∃ W : Polynomial ℝ, d.g = (X-C (d.b.s.x i))^(2*d.m) * W := by
  obtain ⟨U,hU,_⟩ := d.b.s.vanish_split i
  have h : (X-C (d.b.s.x i))^(2*d.m) ∣ d.b.H := by
    rw [Shape.H,baseShape,hU,mul_pow,mul_assoc]
    exact dvd_mul_right _ _
  rw [g,leading,pow_succ]
  exact h.trans (dvd_mul_of_dvd_right (dvd_mul_left _ _) _)

theorem g_site (i : Tag) : d.g.eval (d.b.s.x i) = 0 := by
  simp [g,leading,d.b.vanish]

end Construction

end
end SmalePugh.Proof.Scales
end

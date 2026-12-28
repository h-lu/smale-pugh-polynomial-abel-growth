module

public import SmalePugh.Proof.ClusterShape
import Mathlib.Tactic.Linarith

/-!
# Choosing the amplitude margins before solving the matching equations
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Scales
open SmalePugh.Support
@[expose] public section


open Polynomial Nodes Kinetics Gaps Support.Growth Support.Moments Real

variable {m M : ℕ}

theorem cluster_limit (i : Tag) :
    Tendsto (fun u => (cluster u).x i) pointFilter (𝓝 0) := by
  have h : Tendsto (fun u : ℝ => u) pointFilter (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds
    tendsto_id
  have hh := h.const_mul (place i)
  rw [mul_zero] at hh
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin,h.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/6))]
    with u hu hv
  exact congrArg (place i * ·) (ite_eq_left (show u ∈ Ioo (0:ℝ) (1/6) from ⟨hu,hv⟩)).symm

theorem product_limit (m : ℕ) (t : ℝ) :
    Tendsto (fun u => (baseShape (cluster u) m).eval t) pointFilter (𝓝 (t^(8*m))) := by
  have h (i : Tag) : Tendsto (fun u => t-(cluster u).x i) pointFilter (𝓝 t) := by
    simpa using (cluster_limit i).const_sub t
  have hv := (tendsto_finsetProd Finset.univ fun i _ => h i).pow (2*m)
  simp only [Finset.prod_const,Finset.card_univ,Tag,Fintype.card_prod,Fintype.card_bool,
    ← pow_mul,show 2*2*(2*m) = 8*m by omega] at hv
  simpa only [baseShape,eval_pow,Sites.vanish,rootsOn_eval] using hv

theorem shape_limit (hm : 0 < m) :
    PolyLimit pointFilter (fun u => (formed hm (cluster u)).H) (W (width m)) (width m) := by
  refine ⟨(degree_W (by unfold width; omega)).le,
    Eventually.of_forall fun u => (formed hm (cluster u)).degree,fun t => ?_⟩
  have ha := product_limit m 0
  have hb := product_limit m 1
  rw [zero_pow (by omega)] at ha
  rw [one_pow] at hb
  have hu := (product_limit m t).mul ((ha.mul_const t).add (hb.mul_const (1-t)))
  simpa only [Shape.H,formed,eval_mul,eval_add,eval_sub,eval_X,eval_one,eval_C,W,eval_pow,
    width,Nat.add_sub_cancel,one_mul,zero_mul,zero_add] using hu

def background (H : Polynomial ℝ) : Pair := (C (-1/2)*(H^2).derivative,0)

theorem background_degree {H : Polynomial ℝ} (hd : H.natDegree ≤ M) :
    DegreeLE (background H) (2*M) := by
  refine ⟨(natDegree_C_mul_le _ _).trans ?_,by simp [background]⟩
  rw [natDegree_derivative,natDegree_pow]
  omega

theorem background_limit {α : Type} {l : Filter α} {A : α → Polynomial ℝ}
    {H : Polynomial ℝ} (h : PolyLimit l A H M) :
    Tendsto (fun i => scale (background (A i))) l (𝓝 (scale (background H))) := by
  have hu : PolyLimit l (fun i => A i^2) (H^2) (2*M) := by
    refine ⟨by have hd := h.deg;  rw [natDegree_pow]; omega,?_,fun t => ?_⟩
    · filter_upwards [h.bound] with i hi; rw [natDegree_pow]; omega
    simp only [eval_pow]; exact (h.limit _).pow _
  apply Generic.scale_limit (background_degree h.deg) (h.bound.mono fun i hi => background_degree hi)
    _ (fun _ => tendsto_const_nhds)
  intro j
  simp only [background,coeff_C_mul]
  exact (hu.derivative.coeff j).const_mul _

theorem background_pos (M : ℕ) (hm : 0 < M) : 0 < scale (background (W M)) := by
  apply scale_pos
  intro he
  have h : C (-1/2 : ℝ)*(W M ^ 2).derivative = 0 := congrArg Prod.fst he
  have hd := derivative_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (by simp))
  rw [natDegree_pow,degree_W hm] at hd
  omega


structure Margins (H : Polynomial ℝ) (r R r₀ R₀ Z : ℝ) : Prop where
  pos : 0 < scale (background H)
  small : scale (background H) * r₀ < r
  large : R < scale (background H) * R₀
  inner : 0 < r₀
  outer : 0 < R₀
  lower : 0 < Z
  high : 1 < r₀ * √Z
  low : R₀ * H.eval 0 < 1

theorem prepare (hm : 0 < m) (k : ℕ) {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    ∃ (b : Shape m) (r₀ R₀ Z : ℝ), Margins b.H r R r₀ R₀ Z ∧
      Independent b.H (width m) k Z := by
  let s := scale (background (W (width m)))
  have hs : 0 < s := background_pos _ (Nat.succ_pos _)
  let r₀ := r/(2*s)
  let R₀ := 2*R/s
  let Z := (2/r₀)^2
  have hr₀ : 0 < r₀ := by unfold r₀; positivity
  have hR₀ : 0 < R₀ := by have := hr.trans hR; unfold R₀; positivity
  have hZ : 0 < Z := by unfold Z; positivity
  have hi : 1 < r₀ * √Z := by
    rw [show Z = _ from rfl,sqrt_sq (by positivity)]
    field_simp
    norm_num
  have hu : s * r₀ < r := by unfold r₀; field_simp; linarith
  have hv : R < s * R₀ := by unfold R₀; field_simp; linarith
  have hx := shape_limit hm
  have ht := background_limit hx
  have ha : R₀ * (W (width m)).eval 0 < 1 := by
    simp [W,width,zero_pow (show 8*m ≠ 0 by omega)]
  obtain ⟨u,hp,h₁,h₂,h₃,h₄⟩ := ((ht.eventually (lt_mem_nhds hs)).and
    (((ht.mul_const r₀).eventually (gt_mem_nhds hu)).and
    (((ht.mul_const R₀).eventually (lt_mem_nhds hv)).and
    ((((hx.limit 0).const_mul R₀).eventually (gt_mem_nhds ha)).and
      (stable (Nat.succ_pos _) hZ k hx))))).exists
  exact ⟨formed hm (cluster u),r₀,R₀,Z,⟨hp,h₁,h₂,hr₀,hR₀,hZ,hi,h₃⟩,h₄⟩


end
end SmalePugh.Proof.Scales
end

module

public import SmalePugh.Proof.TwoProfiles
import Mathlib.Tactic.Linarith

/-!
# Two nonnegative polynomial heights with a constant sum
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Nodes
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Polynomial Kinetics

variable {n q : ℕ} {s : Sites} (p : Data true n q) (f : Bumps s) (D : Tag → ℝ)

def room (s : Sites) (δ : ℝ) :=
  C ((δ^(q+2))⁻¹) - (pairLocal p s D true δ + pairLocal p s D false δ)

def twin (i : Bool) (δ : ℝ) :=
  pairLocal p s D i δ + f.weight (2*(q+2)) i * room p D s δ

theorem twin_sum (δ : ℝ) :
    twin p f D true δ + twin p f D false δ = C ((δ^(q+2))⁻¹) := by
  rw [twin,twin,add_add_add_comm,← add_mul,
    show f.weight (2*(q+2)) true + f.weight (2*(q+2)) false = 1 from f.weight_sum _ true,
    one_mul,room,add_sub_cancel]

theorem room_ends (s : Sites) (δ : ℝ) :
    (room p D s δ).eval 0 = (room p D s δ).eval 1 := by
  simp only [room,eval_sub,eval_add,eval_C,pairLocal_ends]

theorem twin_ends (i : Bool) (δ : ℝ) :
    (twin p f D i δ).eval 0 = (twin p f D i δ).eval 1 := by
  simp only [twin,eval_add,eval_mul,room_ends,pairLocal_ends,f.weight_ends]

theorem room_degree (s : Sites) (δ : ℝ) :
    (room p D s δ).natDegree ≤ 13*(q+2) :=
  (natDegree_sub_le _ _).trans (max_le (by simp)
    ((natDegree_add_le _ _).trans (max_le (pairLocal_degree _ _ _ _ _) (pairLocal_degree _ _ _ _ _))))

theorem twin_degree (i : Bool) (δ : ℝ) :
    (twin p f D i δ).natDegree ≤ (13+4*f.separator.natDegree)*(q+2) := by
  refine (natDegree_add_le _ _).trans (max_le
    ((pairLocal_degree p s D i δ).trans (Nat.mul_le_mul_right _ (by omega))) ?_)
  exact (natDegree_mul_le_of_le (f.weight_degree _ _) (room_degree p D s δ)).trans_eq
    (by ring)

theorem room_limit (s : Sites) (t : ℝ) :
    Tendsto (fun z : ℝ × ℝ => z.1^(q+2)*(room p D s z.1).eval z.2) (approach t) (𝓝 1) := by
  have hh := ((pairLocal_small p s D true t).add (pairLocal_small p s D false t)).const_sub 1
  rw [add_zero,sub_zero] at hh
  refine hh.congr' ?_
  filter_upwards [pos_param t] with z hz
  rw [room,eval_sub,eval_C,eval_add,mul_sub,mul_inv_cancel₀ (by positivity),mul_add]

theorem room_positive (s : Sites) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ t ∈ Icc (0:ℝ) 1, 0 < (room p D s δ).eval t := by
  apply filter_uniform isCompact_Icc
  intro t _
  filter_upwards [(room_limit p D s t).eventually (lt_mem_nhds zero_lt_one),pos_param t]
    with z hz hu
  exact pos_of_mul_pos_right hz (pow_nonneg hu.le _)

theorem twin_ge (i : Bool) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ t ∈ Icc (0:ℝ) 1,
      (pairLocal p s D i δ).eval t ≤ (twin p f D i δ).eval t := by
  filter_upwards [room_positive p D s] with δ hδ t ht
  rw [twin,eval_add,eval_mul]
  exact le_add_of_nonneg_right (mul_nonneg (f.weight_bound _ _ ht) (hδ _ ht).le)

theorem twin_nonneg (i : Bool) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ (twin p f D i δ).eval t :=
  (twin_ge p f D i).mono fun _ hδ t ht => (pairLocal_nonneg _ _ _ _ _ _).trans (hδ t ht)

theorem twin_limit (i : Bool) (t : ℝ) :
    Tendsto (fun z : ℝ × ℝ => z.1^(q+2) * (twin p f D i z.1).eval z.2)
      (approach t) (𝓝 ((f.weight (2*(q+2)) i).eval t)) := by
  have he := (pairLocal_small p s D i t).add
    ((((f.weight (2*(q+2)) i).continuous.tendsto _).comp (local_time t)).mul (room_limit p D s t))
  rw [zero_add,mul_one] at he
  exact he.congr (fun z => by simp only [twin,eval_add,eval_mul,mul_add,Function.comp_apply]; ring)

theorem at_site (c v : ℝ) :
    Tendsto (fun z : ℝ × ℝ => (z.1,readAt c z.1 z.2)) (approach v) (approach c) :=
  tendsto_fst.prodMk (read_limit (δ := id) tendsto_id c v)

theorem twin_local (i j : Bool) :
    LocalLimit (𝓝[>] 0) (closeUp id (s.x (i,j)) (fun δ => (twin p f D i δ).eval))
      (localQ p D (i,j)).eval := by
  intro v
  have hh := damped_contact (f.weight_dvd (2*(q+2)) i j) (by omega : q+2 < 2*(q+2)) v
  have hw := (room_limit p D s _).comp (at_site (s.x (i,j)) v)
  have hu := (pairLocal_limit p s D i j v).add (hh.mul hw)
  rw [zero_mul,add_zero] at hu
  refine hu.congr' ?_
  filter_upwards [pos_param v] with z hz
  simp only [Function.comp_apply,closeUp,id_eq,twin,eval_add,eval_mul]
  field_simp


end
end SmalePugh.Proof.Nodes
end

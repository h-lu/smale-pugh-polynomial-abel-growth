module

public import SmalePugh.Proof.NegativeMatch
public import SmalePugh.Proof.SegmentExtension
import Mathlib.Tactic.Linarith

/-!
# The exact end and site values of the selected family
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Second
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Kinetics Generic Gaps Nodes Polynomial Real

structure Matched {g : Polynomial ℝ} {n q m : ℕ} (d : Design g n q m) where
  v : ℝ → Knobs
  limit : Tendsto v pointFilter (𝓝 0)
  eq : ∀ᶠ δ in pointFilter, ∀ i, d.main δ (v δ) (d.origin i) = d.aim δ (v δ) i

namespace Matched
variable {g : Polynomial ℝ} {n q m : ℕ} {d : Design g n q m} (a : Matched d)

def P (δ : ℝ) := d.P δ (a.v δ)
def Y (δ : ℝ) := extendBy (d.main δ (a.v δ)) (d.b.ideal 0)
def R (j : Bool) (δ : ℝ) := d.b.R (a.v δ) j
def U (δ : ℝ) := (negative g (a.P δ)).U (δ^(2*q)) (a.Y δ)
def pair (δ : ℝ) := quadratic g (a.P δ) (δ^(2*q))

theorem U_eq (δ t : ℝ) :
    a.U δ t = (a.P δ).eval t ^ 2 + 2*δ^(2*q)*a.Y δ t := by
  simp only [U,Drive.U,negative,eval_pow]

theorem R_limit (j : Bool) : Tendsto (a.R j) pointFilter (𝓝 (d.b.R 0 j)) :=
  d.R_limit a.limit j

theorem Y_limit : TendstoUniformlyOn a.Y (d.b.ideal 0) pointFilter unitSeg :=
  (extend_global (d.main_limit tendsto_id a.limit)).mono (subset_univ _)

theorem Y_along : LocalLimit pointFilter a.Y (d.b.ideal 0) :=
  extend_local (d.main_limit tendsto_id a.limit) (continuous_iff_continuousAt.mpr
    fun t => (d.b.ideal_deriv 0 t).continuousAt)

theorem EQ : ∀ᶠ δ in pointFilter, Correction (negative g (a.P δ)) (δ^(2*q)) (δ^(2*q+2))
    (a.Y δ) := by
  refine take_correction (δ := id) tendsto_id a.Y_limit
    (fun u _ => (d.b.ideal_deriv 0 u).continuousAt.continuousWithinAt) ?_
  filter_upwards [self_mem_nhdsWithin] with δ hd
  have h₀ : 0 < δ := hd
  exact extend_deriv _ ((negative g (a.P δ)).based (δ^(2*q)) h₀
    (pow_pos h₀ (2*q+2)) (left_mem_Icc.mpr zero_le_one) (-d.b.a)).2

theorem ends : ∀ᶠ δ in pointFilter, a.U δ 0 = a.U δ 1 := by
  filter_upwards [a.eq,self_mem_nhdsWithin] with δ he hd
  have h₀ : 0 < δ := hd
  have hr : a.Y δ 0 = -d.b.a := (extend_eq (left_mem_Icc.mpr zero_le_one)).trans ((negative g (a.P δ)).based (δ^(2*q)) h₀
    (pow_pos h₀ (2*q+2)) (left_mem_Icc.mpr zero_le_one) (-d.b.a)).1
  have hh : a.Y δ 1 = -d.b.a := (extend_eq (right_mem_Icc.mpr zero_le_one)).trans ((he none).trans (d.aim_none _ _))
  rw [a.U_eq,a.U_eq,hr,hh,P,d.P_ends]

theorem down_value (j : Bool) (δ : ℝ) :
    (a.P δ).eval (d.s.x (false,j)) = δ^q * a.R j δ := d.negative_mark _ _ _

theorem site_values (j : Bool) :
    ∀ᶠ δ in pointFilter, a.U δ (d.s.x (false,j)) =
      (δ^(2*q+1))^2 * (d.Q (false,j)).eval 0 ^ 2 := by
  filter_upwards [a.eq,a.limit.eventually d.b.admissible] with δ he hp
  have hh : a.Y δ (d.s.x (false,j)) = d.aim δ (a.v δ) (some j) :=
    (extend_eq (Ioo_subset_Icc_self (d.s.inside _))).trans (he (some j))
  have hr : (a.R j δ)^2 = d.b.level (a.v δ) j := sq_sqrt (hp.2 j).le
  rw [a.U_eq,a.down_value,hh,mul_pow,hr]
  simp only [Background.level,Design.aim,Design.origin,Design.datum]
  ring

theorem P_limit : LocalLimit pointFilter (fun δ => (a.P δ).eval) (d.b.H 0).eval :=
  fun t => d.P_limit (small_param t) (a.limit.comp tendsto_fst) tendsto_snd d.b.level_pos

theorem U_limit : LocalLimit pointFilter a.U (fun t => (d.b.H 0).eval t ^ 2) := by
  intro t
  have he := ((a.P_limit t).pow 2).add ((((small_param t).pow (2*q)).const_mul 2).mul (a.Y_along t))
  rw [zero_pow (by have := d.p.length; omega : 2*q ≠ 0),mul_zero,zero_mul,add_zero] at he
  simp only [a.U_eq]
  exact he

end Matched

end
end SmalePugh.Proof.Second
end

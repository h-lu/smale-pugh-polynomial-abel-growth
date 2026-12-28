module

public import SmalePugh.Proof.ScaleMatch
import Mathlib.Tactic.Linarith

/-!
# A single matched family with both reference paths
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Scales
open SmalePugh.Support
@[expose] public section


open Polynomial Nodes Kinetics Gaps Support.Growth Real

structure Chosen (d : Construction) where
  v : ℝ → Control
  limit : Tendsto v pointFilter (𝓝 0)
  eq : ∀ᶠ δ in pointFilter, ∀ i j, d.main δ (v δ) i (stop d.b.s j) = d.aim δ i j

theorem Construction.choose (d : Construction) : Nonempty (Chosen d) :=
  let ⟨v,hv,he⟩ := d.matched
  ⟨⟨v,hv,he⟩⟩

namespace Chosen
variable {d : Construction} (a : Chosen d)

def pair (δ : ℝ) := d.eqn δ (a.v δ)
def sys (i : Bool) (δ : ℝ) := d.drive δ (a.v δ) i 0
def Y (i : Bool) (δ : ℝ) := extendBy (d.main δ (a.v δ) i) (d.ideal i)
def U (i : Bool) (δ : ℝ) := (a.sys i δ).U (d.h δ) (a.Y i δ)
def signSpeed (i : Bool) (δ t : ℝ) := -2*sgn i*(a.pair δ).2.eval t

theorem degree (δ : ℝ) : DegreeLE (a.pair δ) d.deg := d.degree _ _

theorem scale : Tendsto (fun δ => SmalePugh.scale (a.pair δ)) pointFilter
    (𝓝 (SmalePugh.scale (background d.b.H))) := d.scale_limit tendsto_id a.limit

theorem U_eq (i : Bool) (δ t : ℝ) :
    a.U i δ t = (d.F δ).eval t + 2*d.h δ*a.Y i δ t := by
  rw [U,Drive.U,sys,d.drive_eval,zero_add]

theorem Y_limit (i : Bool) :
    TendstoUniformlyOn (a.Y i) (d.ideal i) pointFilter unitSeg :=
  (extend_global (d.ground.zeroth_shot tendsto_id a.limit (left_mem_Icc.mpr zero_le_one)
    (d.ideal_rate i) tendsto_const_nhds)).mono (subset_univ _)

theorem Y_along (i : Bool) : LocalLimit pointFilter (a.Y i) (d.ideal i) :=
  extend_local (d.ground.zeroth_shot tendsto_id a.limit (left_mem_Icc.mpr zero_le_one)
    (d.ideal_rate i) tendsto_const_nhds) (d.ideal_cont i)

theorem U_limit (i : Bool) :
    LocalLimit pointFilter (a.U i) (fun t => d.b.H.eval t ^ 2) := by
  intro t
  have hv := (d.F_limit (tendsto_fst (g := 𝓝 t)) tendsto_snd).add
    (((d.h_small.comp tendsto_fst).const_mul 2).mul (a.Y_along i t))
  rw [mul_zero,zero_mul,add_zero] at hv
  simp only [a.U_eq]
  exact hv

theorem actual (i : Bool) :
    ∀ᶠ δ in pointFilter, Correction (a.sys i δ) (d.h δ) (d.τ δ) (a.Y i δ) := by
  filter_upwards [d.ground.actual_shot tendsto_id a.limit (left_mem_Icc.mpr zero_le_one)
    (d.ideal_rate i) tendsto_const_nhds] with δ he
  apply extend_deriv (F := (a.sys i δ).rhs (d.h δ) (d.τ δ)) _ he

theorem init (i : Bool) {δ : ℝ} (hδ : 0 < δ) : a.Y i δ 0 = d.ideal i 0 :=
  (extend_eq (left_mem_Icc.mpr zero_le_one)).trans (((a.sys i δ).based (d.h δ) hδ
    (d.τ_pos hδ) (left_mem_Icc.mpr zero_le_one) (d.ideal i 0)).1)

theorem ends (i : Bool) : ∀ᶠ δ in pointFilter, a.U i δ 0 = a.U i δ 1 := by
  filter_upwards [a.eq,self_mem_nhdsWithin] with δ he hp
  have hf : a.Y i δ 1 = d.ideal i 0 :=
    (extend_eq (right_mem_Icc.mpr zero_le_one)).trans ((he i none).trans (d.aim_none δ i))
  rw [a.U_eq,a.U_eq,d.F_ends,hf,a.init i hp]

theorem active (i j : Bool) :
    ∀ᶠ δ in pointFilter, a.Y i δ (d.b.s.x (i,j)) = 0 := by
  filter_upwards [a.eq] with δ he
  exact (extend_eq (Ioo_subset_Icc_self (d.b.s.inside _))).trans
    ((he i (some (i,j))).trans (d.aim_active _ _ _))

theorem inactive (i j : Bool) :
    ∀ᶠ δ in pointFilter, 2*d.h δ*a.Y i δ (d.b.s.x (!i,j)) = d.η δ ^ 2 := by
  filter_upwards [a.eq] with δ he
  have hh : a.Y i δ (d.b.s.x (!i,j)) = d.aim δ i (some (!i,j)) :=
    (extend_eq (Ioo_subset_Icc_self (d.b.s.inside _))).trans (he i (some (!i,j)))
  rw [hh,d.aim_other]

end Chosen

end
end SmalePugh.Proof.Scales
end

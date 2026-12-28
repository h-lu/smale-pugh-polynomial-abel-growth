module

public import SmalePugh.Proof.TurnCoordinates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# The endpoint error is uniformly bounded after division by the radial gap
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Compress
open Support Support.Flow Support.Lens Support.Compression Support.Planar
@[expose] public section

namespace Design
open Turn

variable (D : Design) {o : Bool} {σ r e C : ℝ} {n : ℕ}

def endQ (o : Bool) (σ r : ℝ) :=
  σ*Lens.ev D.Q (D.place (pole o) (1+σ*r))/D.G (pole o)^3

theorem pole_G (hη : 0 < D.η) (o : Bool) : 0 < D.G (pole o) :=
  D.G_pos hη (by cases o <;> norm_num [pole])

theorem endQ_bound (hf : Fits D.m n D.η D.Q D.A) (o : Bool) (σ : ℝ) :
    ∃ C, 0 < C ∧ ∀ r ∈ Ioo (0:ℝ) 1, |D.endQ o σ r/r| < C := by
  have hd : ContDiff ℝ 1 (D.endQ o σ) := by unfold endQ place; fun_prop
  have hz : D.endQ o σ 0 = 0 := by
    simp only [endQ,place,Lens.ev,mul_zero,add_zero,mul_one,G]
    cases o <;> simp [pole,hf.2.1,hf.2.2]
  have hl : LocallyLipschitzOn (Icc (0:ℝ) 1) (D.endQ o σ) := by
    intro r _
    obtain ⟨K,U,hU,hK⟩ := (hd.contDiffAt (x := r)).exists_lipschitzOnWith
    exact ⟨K,U,mem_nhdsWithin_of_mem_nhds hU,hK⟩
  obtain ⟨K,hK⟩ := hl.exists_lipschitzOnWith_of_compact isCompact_Icc
  refine ⟨K+1,by positivity,fun r hr => ?_⟩
  have he := hK.dist_le_mul r (Ioo_subset_Icc_self hr) 0 (left_mem_Icc.mpr zero_le_one)
  rw [Real.dist_eq,hz,sub_zero,Real.dist_eq,sub_zero,abs_of_pos hr.1] at he
  rw [abs_div,abs_of_pos hr.1]
  exact lt_of_le_of_lt ((div_le_iff₀ hr.1).mpr he) (lt_add_one _)

@[simp] theorem L_at (o : Bool) : D.L (pole o) = D.G (pole o) := by
  cases o <;> simp [L,G,chord,graph,pole]

theorem B_at (hη : 0 < D.η) (o : Bool) (hσ : σ ∈ signs) (e r : ℝ) :
    D.B e (pole o) (1+σ*r) = D.G (pole o)^2 *
      (slope r + drift (tilt o σ D.τ) e*r) := by
  have hn := (D.pole_G hη o).ne'
  rw [B,clearedG,D.L_at,← F_slope hσ,(F_deriv _).deriv]
  have hh : D.theta e * pole o = D.τ / Real.log (1/e) * D.G (pole o) * pole o := by
    unfold theta
    cases o
    · simp [pole]
    rw [show D.L 1 = D.G 1 from D.L_at true]
    simp only [pole,ite_true]
    ring
  rw [hh,drift,tilt]
  ring

theorem C_at (o : Bool) (hσ : σ ∈ signs) (r : ℝ) :
    D.C (pole o) (1+σ*r) = D.G (pole o)^3*(σ*cubic r) := by
  rw [C,clearedF,D.L_at,← F_cubic hσ,F]
  ring

theorem turnDen_zero (hη : 0 < D.η) (o : Bool) (hσ : σ ∈ signs) (e r y : ℝ) :
    D.turnDen o σ e 0 r y = D.G (pole o)^3*cubic r*r/e := by
  have hn := (D.pole_G hη o).ne'
  simp only [turnDen,position,zero_pow (by decide : 2 ≠ 0),zero_mul,mul_zero,sub_zero,
    div_one,one_mul,add_zero,D.C_at o hσ,V,add_sub_cancel_left]
  rw [show D.G (pole o)^3 * (σ*cubic r) * (D.G (pole o) * (σ*r)/e) =
    D.G (pole o)^3 * cubic r * r / e * D.G (pole o) * (σ*σ) by ring,
    sign_sq hσ,mul_one,mul_div_cancel_right₀ _ hn]

theorem turnRHS_zero (hη : 0 < D.η) (o : Bool) (hσ : σ ∈ signs) (he : 0 < e)
    (hr : r ∈ Ioo (0:ℝ) 1) (y : ℝ) :
    D.turnRHS o σ e 0 r y = speed o (drift (tilt o σ D.τ) e) (-e*(D.endQ o σ r/r)) r := by
  have hn := (D.pole_G hη o).ne'
  have hm := (cubic_pos hr).ne'
  have ht := hr.1.ne'
  rw [turnRHS,D.turnDen_zero hη o hσ]
  simp only [turnNum,position,zero_pow (by decide : 2 ≠ 0),zero_mul,mul_zero,sub_zero,X,
    D.B_at hη o hσ,V,add_sub_cancel_left,speed,quad,endQ]
  field_simp
  rcases hσ with hσ|hσ <;> change σ = _ at hσ <;> rw [hσ] <;> ring

theorem endpoint_control (hη : 0 < D.η) (o : Bool) (hσ : σ ∈ signs) (he : 0 < e)
    (hr : r ∈ Ioo (0:ℝ) 1) (hq : |D.endQ o σ r/r| < C) (y : ℝ) :
    0 < D.turnDen o σ e 0 r y ∧
    Squeezed o (drift (tilt o σ D.τ) e) (C*e) r (D.turnRHS o σ e 0 r y) := by
  rw [D.turnDen_zero hη o hσ,D.turnRHS_zero hη o hσ he hr]
  have hc := cubic_pos hr
  refine ⟨div_pos (mul_pos (mul_pos (pow_pos (D.pole_G hη o) _) hc) hr.1) he,?_⟩
  obtain ⟨ha,hb⟩ := abs_lt.mp hq
  have hu := mul_lt_mul_of_pos_left ha he
  have hv := mul_lt_mul_of_pos_left hb he
  cases o <;> norm_num [Squeezed,speed,dir,quad] <;>
    constructor <;> apply (div_lt_div_iff_of_pos_right hc).mpr <;> linarith

end Design

end
end SmalePugh.Proof.Compress
end

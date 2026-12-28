module

public import SmalePugh.Proof.FamilyAlgebra
import Mathlib.Tactic.Linarith

/-!
# A compact set of four divided coefficients over the cubic chart
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Cub
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Polynomial

open Inverse

abbrev Direction := Fin 4 → ℝ
abbrev Bundle := Chart × Direction

def gauge (v : Direction) : ℝ := max (max |v 0| |v 1|) (max |v 2| |v 3|)

def ray (x : Chart) : Direction :=
  ![x 8/x.delta, x 7/x.delta, x 2*x 6/x.delta, x 2*x.beta/x.delta]

def tailMix (y : Bundle) (z : ℂ) :=
  (y.2 2:ℂ)*I₁ y.1 z + y.2 3*I₂ y.1 z

def mix (y : Bundle) (z : ℂ) :=
  (y.2 0:ℂ)*coefB y.1 z + y.2 1*coefA y.1 z + tailMix y z

theorem tail_family (y : Bundle) : HolomorphicFamily tailMix y 0 := by
  have ha := (I₁_family y.1).comp (q := y) (u := Prod.fst) analyticAt_fst
  have hb := (I₂_family y.1).comp (q := y) (u := Prod.fst) analyticAt_fst
  exact (ha.real_mul (c := fun v => v.2 2) (by apply ContDiffAt.analyticAt; fun_prop)).add
    (hb.real_mul (c := fun v => v.2 3) (by apply ContDiffAt.analyticAt; fun_prop))

theorem mix_family (y : Bundle) : HolomorphicFamily mix y 0 := by
  have ha := (A_family y.1).comp (q := y) (u := Prod.fst) analyticAt_fst
  have hb := (B_family y.1).comp (q := y) (u := Prod.fst) analyticAt_fst
  exact ((hb.real_mul (c := fun v => v.2 0) (by apply ContDiffAt.analyticAt; fun_prop)).add
    (ha.real_mul (c := fun v => v.2 1) (by apply ContDiffAt.analyticAt; fun_prop))).add
      (tail_family y)

theorem tail_spec (x : Chart) :
    ∀ᶠ y : Chart × ℂ in 𝓝 (x,0), y.1.valid →
      I (shift y.1 0 0).data y.2 = (y.1.delta:ℂ) * tailMix (y.1,ray y.1) y.2 := by
  filter_upwards [transverse x] with ⟨v,z⟩ h hv
  dsimp only at *
  rw [shift_slice v hv.1,h]
  by_cases hd : v.delta = 0
  · obtain ⟨_,_,hl|⟨hα,hβ⟩⟩ := (delta_zero v hv).mp hd <;> simp [*]
  simp [tailMix,ray]
  field_simp [Complex.ofReal_ne_zero.mpr hd]

theorem mix_spec (x : Chart) :
    ∀ᶠ y : Chart × ℂ in 𝓝 (x,0), y.1.valid →
      I y.1.data y.2 = (y.1.delta:ℂ) * mix (y.1,ray y.1) y.2 := by
  filter_upwards [tail_spec x] with ⟨v,z⟩ h hv
  dsimp only at *
  have he := coefAB v z
  rw [h hv] at he
  rw [← sub_add_cancel (I v.data z) ((v.delta:ℂ)*tailMix (v,ray v) z),← he]
  by_cases hd : v.delta = 0
  · obtain ⟨ha,hb,_⟩ := (delta_zero v hv).mp hd
    simp [hd,ha,hb]
  simp only [mix,mul_add]
  simp [ray]
  field_simp [Complex.ofReal_ne_zero.mpr hd]

theorem gauge_ray (x : Chart) (hx : x.valid) (hd : 0 < x.delta) : gauge (ray x) = 1 := by
  simp [gauge,ray,abs_div,abs_mul,abs_of_pos hd,abs_of_nonneg hx.2,
    max_div_div_right hd.le]
  exact div_self hd.ne'

theorem ray_bound (x : Chart) (hx : x.valid) (hd : 0 < x.delta) : ‖ray x‖ ≤ 1 := by
  have h := (gauge_ray x hx hd).le
  simp only [gauge,max_le_iff] at h
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)).mpr
  intro i; rw [Real.norm_eq_abs]
  fin_cases i
  · exact h.1.1
  · exact h.1.2
  · exact h.2.1
  · exact h.2.2

end
end SmalePugh.Proof.Cub
end

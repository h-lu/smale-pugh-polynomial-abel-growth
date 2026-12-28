module

public import SmalePugh.Proof.LargeOcticDisc
import Mathlib.Tactic.Linarith

/-!
# Exclusion of all real roots outside a saturated scaled disc
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Weight
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Cub Inverse Polynomial
open scoped ContDiff


variable {p : Pair} {R d ρ : ℝ} {g : ℂ → ℂ}

theorem saturated (h₈ : 8 ≤ zeros (DC p) (disc ρ))
    (hJ : zeros (DC p) (joined p ρ) ≤ 8) {r : ℝ} (hr : r ∈ realZeros p) : |r| ≤ ρ := by
  by_contra h
  have hu := (D_analytic p r hr.1).analyticOrderAt_ne_zero.mpr hr.2
  have hx : (r:ℂ) ∈ joined p ρ \ disc ρ :=
    ⟨Or.inr ⟨r,hr.1,rfl⟩,mt real_disc.mp h⟩
  have hn : 1 ≤ zeros (DC p) (joined p ρ \ disc ρ) := by
    refine le_trans ?_ (order_le_zeros _ hx)
    rw [order_real hr.1]
    exact Order.one_le_iff_pos.mpr (pos_of_ne_zero hu)
  rw [zeros_split _ (show disc ρ ⊆ joined p ρ from subset_union_left)] at hJ
  exact (by decide : ¬ (8:ENat)+1 ≤ 8) ((add_le_add h₈ hn).trans hJ)

def Covers (p : Pair) (d R : ℝ) (g : ℂ → ℂ) : Prop :=
  zeros g (disc R) = 8 ∧ ∀ z ∈ disc R, (d:ℂ)*z ∈ domain p (-1) ∧
    analyticOrderAt (DC p) (d*z) = analyticOrderAt g z

theorem Covers.noncenter (hc : Covers p d R g) (hR : 0 < R) : ¬Center p (-1) := by
  have hm : (0:ℂ) ∈ disc R := Metric.mem_closedBall_self hR.le
  have h := (hc.2 0 hm).2
  rw [mul_zero,← inverse_order (zero_mem _ _) (backward_zero _ _)] at h
  exact mt germ_center.mp (ne_top_of_le_ne_top (by decide : (8:ENat) ≠ ⊤)
    (h.le.trans ((order_le_zeros _ hm).trans hc.1.le)))

theorem Covers.normalized_mass (hc : Covers p d R g) (hR : 0 < R) (hd : 0 < d) :
    8 ≤ zeros (DC (rescale (scale p) p)) (disc (scale p*(d*R))) := by
  have hs := scale_pos (noncenter_ne (hc.noncenter hR))
  let m := fun z : ℂ => (scale p:ℂ)*(d*z)
  have hi : Function.Injective m :=
    fun _ _ he => mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hd.ne')
      (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hs.ne') he)
  have h₁ : m '' disc R ⊆ disc (scale p*(d*R)) := by
    rintro _ ⟨z,hz,rfl⟩
    dsimp only [m]
    rw [mem_disc,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
      Real.norm_eq_abs,abs_of_pos hs,abs_of_pos hd]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mem_disc.mp hz) hd.le) hs.le
  apply le_trans _ (zeros_mono _ h₁)
  rw [zeros_image (f := g) hi.injOn, hc.1]
  exact fun z hz => (rescale_order hs.ne' (hc.2 z hz).1).trans (hc.2 z hz).2

theorem Covers.all_small (hc : Covers p d R g) (hp : DegreeLE p 3)
    (hR : 0 < R) (hd : 0 < d)
    (hJ : ∀ P, NormalizedNoncenter P → 7 ≤ zeros (DC P) (disc (scale p*(d*R))) →
      zeros (DC P) (joined P (scale p*(d*R))) ≤ 8) :
    ∀ r ∈ realZeros p, |r| ≤ d*R := by
  intro r hr
  have hn := hc.noncenter hR
  have hs := scale_pos (noncenter_ne hn)
  have hm := hc.normalized_mass hR hd
  obtain ⟨hu,he⟩ := dilate_order hs.ne' hr.1
  have ho := order_root hu (he ▸ (D_analytic p _ hr.1).analyticOrderAt_ne_zero.mpr hr.2)
  have hx := saturated hm (hJ _ (normalized hp hn) ((by decide : (7:ENat) ≤ 8).trans hm)) ho
  rwa [abs_mul,abs_of_pos hs,mul_le_mul_iff_right₀ hs] at hx

end
end SmalePugh.Proof.Weight
end

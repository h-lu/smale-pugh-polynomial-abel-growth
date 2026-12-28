module

public import SmalePugh.Proof.PackedLimit
import Mathlib.Tactic.Linarith

/-!
# Separating the cells and retaining an integrable tail in every one
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Kinetics
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Polynomial Finset

structure Cuts (L : ℕ) where
  value : ℕ → ℝ → ℝ
  lo : ∀ u, 0 < u → value 0 u ≤ -1
  hi : ∀ u, 0 < u → L ≤ value L u
  mid : ∀ k, 0 < k → k < L → ∀ u, value k u = k - (1:ℝ)/2

variable {L m J : ℕ} {w : Fin L → Letter} {u t : ℝ}

def localCut (d : Cuts L) (w : Fin L → Letter) (i : Fin L) (k : ℕ) (u : ℝ) :=
  (d.value k u - point i)/u/(w i).1

theorem cut_time (d : Cuts L) (w : Fin L → Letter) (i : Fin L) (hc : 0 < (w i).1)
    (k : ℕ) (u : ℝ) : cell w i u (localCut d w i k u) = d.value k u / u := by
  rw [cell,localCut,mul_div_cancel₀ _ hc.ne',← add_div,add_sub_cancel]

theorem cut_limits (d : Cuts L) (i : Fin L) (hc : 0 < (w i).1) :
    Tendsto (localCut d w i i.val) (𝓝[>] 0) atBot ∧
    Tendsto (localCut d w i (i.val+1)) (𝓝[>] 0) atTop := by
  constructor
  · apply tendsto_atBot_mono' _
      (f₁ := fun u : ℝ => ((-(1:ℝ)/2)*u⁻¹)/(w i).1) _
      ((tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg (by norm_num)).atBot_div_const hc)
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu' : 0 < u := hu
    change localCut d w i i.val u ≤ _
    rw [localCut,div_eq_mul_inv _ u]
    apply div_le_div_of_nonneg_right _ hc.le
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    by_cases h : i.val = 0
    · rw [point,h,Nat.cast_zero]
      linarith [d.lo u hu']
    rw [d.mid _ (by omega) i.isLt u,point]
    linarith
  apply tendsto_atTop_mono' _
    (f₁ := fun u : ℝ => ((1:ℝ)/2*u⁻¹)/(w i).1) _
    ((tendsto_inv_nhdsGT_zero.const_mul_atTop (by norm_num)).atTop_div_const hc)
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu' : 0 < u := hu
  change _ ≤ localCut d w i (i.val+1) u
  rw [localCut,div_eq_mul_inv _ u]
  apply div_le_div_of_nonneg_right _ hc.le
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  by_cases h : i.val+1 = L
  · rw [point,h]
    have he : (i.val:ℝ)+1 = L := by exact_mod_cast h
    linarith [d.hi u hu']
  rw [d.mid _ (by omega) (by omega) u,point]
  push_cast
  linarith

theorem distance_cell (d : Cuts L) (i : Fin L) (hc : 0 < (w i).1) (hu : 0 < u)
    (ht : t ∈ Icc (localCut d w i i.val u) (localCut d w i (i.val+1) u))
    (j : Fin L) (hne : j ≠ i) :
    (1:ℝ)/2 ≤ |place (point i) (w i).1 u t - point j| := by
  have hlo : d.value i.val u ≤ place (point i) (w i).1 u t := by
    have h := (div_le_iff₀ hu).mp ((div_le_iff₀ hc).mp ht.1)
    unfold place; linarith
  have hhi : place (point i) (w i).1 u t ≤ d.value (i.val+1) u := by
    have h := (le_div_iff₀ hu).mp ((le_div_iff₀ hc).mp ht.2)
    unfold place; linarith
  rcases lt_or_gt_of_ne hne with h|h
  · have he : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast (show j.val+1 ≤ i.val from h)
    rw [d.mid _ (by omega) i.isLt u] at hlo
    apply le_trans _ (le_abs_self _)
    unfold point at *
    linarith
  have he : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from h)
  rw [d.mid _ (by omega) (by omega) u] at hhi
  push_cast at hhi
  apply le_trans _ (neg_le_abs _)
  unfold point at *
  linarith

theorem cell_lower (d : Cuts L) (hw : GoodList m w) (i : Fin L) (J : ℕ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ u : ℝ in 𝓝[>] 0,
      ∀ t ∈ Icc (localCut d w i i.val u) (localCut d w i (i.val+1) u),
        ρ * (w i).2.eval t ≤ lifted m J w i u t := by
  obtain ⟨δ,hδ,hδ'⟩ := cardPoly_lower (point_injective L) i (by norm_num : (0:ℝ)<1/2)
  refine ⟨δ^(2*m),by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin] with u hu t ht
  have hl := hδ' _ (distance_cell d i (hw i).1 hu ht)
  have hk := pow_le_pow_left₀ hδ.le hl (2*m)
  rw [← abs_pow,abs_of_nonneg ((even_two.mul_right m).pow_nonneg _)] at hk
  rw [lifted,packed_eval,cell_eq _ _ hu]
  apply le_add_of_nonneg_of_le (supplement_nonneg _ _ _ _)
  apply le_add_of_nonneg_of_le hu.le
  apply le_trans _ (Finset.single_le_sum (fun j _ => part_nonneg hw j _ _) (mem_univ i))
  rw [home_part _ _ _ (hw i).1 hu]
  exact mul_le_mul_of_nonneg_right hk ((hw i).2.1.2.2 _)

end
end SmalePugh.Proof.Kinetics
end

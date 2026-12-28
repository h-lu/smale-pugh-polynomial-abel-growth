module

public import SmalePugh.Proof.FinalProduct
import Mathlib.Tactic.Linarith

/-!
# Multiplicity bounds for shots from one side of the origin
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Match
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open scoped unitInterval ContDiff
open Polynomial


open PF
namespace Shots

variable {k T : ℝ} {v : Dir} {K : ℝ → Vec} (S : Shots k)

def number (p : Point) (T : ℝ) := zeros (S.divided p) (Ioc 0 T)

theorem rate_mass (h : Regular K) (v : Dir) (T : ℝ) :
    ∀ᶠ p in 𝓝 (pin v), zeros (deriv (S.divided p)) (Ioc 0 T) ≤ zeros (combo K v.2) (Ici 0) := by
  have ha (x : ℝ) (hx : x ∈ Icc 0 T) := S.reduced_analytic v hx.1
  have he : zeros (S.reduced (pin v)) (Icc 0 T) = zeros (combo K v.2) (Icc 0 T) := by
    apply zeros_congr
    intro x hx
    exact analyticOrderAt_congr (identity_right (ha x hx).curry_right
      (h.combo_analytic v.2 _ hx.1) (fun _ he => S.critical h v (hx.1.trans he.le)))
  filter_upwards [stable_real isCompact_Icc ha,analytic_uniform isCompact_Icc ha,
    S.flat_divided v] with p hp hc h₀
  rw [zeros_factor (g := id) (hc.mono Ioc_subset_Icc_self)
    (fun _ _ => analyticAt_id) (fun x hx => hx.1.ne')
    (fun _ _ => Eventually.of_forall (S.reduced_eq h₀))]
  exact (zeros_mono _ Ioc_subset_Icc_self).trans
    (hp.trans (he.trans_le (zeros_mono _ Icc_subset_Ici_self)))

theorem bound (h : Regular K) (v : Dir) (T : ℝ) :
    ∀ᶠ p in 𝓝 (pin v), S.number p T ≤ zeros (combo K v.2) (Ici 0) + 1 := by
  filter_upwards [S.rate_mass h v T,analytic_uniform (isCompact_Icc (a := (0:ℝ)) (b := T))
    (fun _ hx => S.divided_analytic v hx.1)] with p hp ha
  exact (rolle_mass (ha.mono Ioc_subset_Icc_self) ordConnected_Ioc).trans (add_le_add hp le_rfl)

theorem negative_end (h : Regular K) (ht : 0 < T)
    (he : (2*k*v.1 + level v.2 T) * combo K v.2 T < 0) :
    ∀ᶠ p in 𝓝 (pin v), S.number p T ≤ zeros (combo K v.2) (Ici 0) := by
  have h₁ := (S.divided_analytic v ht.le).curry_left.continuousAt
  have h₂ := (S.reduced_analytic v ht.le).curry_left.continuousAt
  have h₃ : S.divided (pin v) T * S.reduced (pin v) T < 0 := by
    rw [S.outer v ht.le,S.critical h v ht.le]; exact he
  filter_upwards [S.rate_mass h v T,analytic_uniform (isCompact_Icc (a := (0:ℝ)) (b := T))
    (fun _ hx => S.divided_analytic v hx.1),S.flat_divided v,
    (h₁.mul h₂).eventually (gt_mem_nhds h₃)] with p hp ha hz hf
  apply le_trans _ hp
  apply product_negative (ha.mono Ioc_subset_Icc_self)
  rw [S.reduced_eq hz,mul_left_comm]
  exact mul_neg_of_pos_of_neg ht hf

theorem positive_end (h : Regular K) (ht : 0 < T)
    (he : 0 < 2*k*v.1 + level v.2 T)
    (hc : ∀ y : ℝ, 0 ≤ y → combo K v.2 y = 0 → 0 < 2*k*v.1 + level v.2 y) :
    ∀ᶠ p in 𝓝 (pin v), S.number p T ≤ 1 := by
  have h₁ := (S.divided_analytic v ht.le).curry_left.continuousAt
  have h₂ : 0 < S.divided (pin v) T := by rw [S.outer v ht.le]; exact he
  have huv : ∀ᶠ p in 𝓝 (pin v), ∀ y ∈ Icc (0:ℝ) T,
      S.reduced p y = 0 → 0 < S.divided p y := by
    apply compact_uniform isCompact_Icc
    intro y hy
    by_cases ho : S.reduced (pin v) y = 0
    · rw [S.critical h v hy.1] at ho
      have ho' : 0 < S.divided (pin v) y := by rw [S.outer v hy.1]; exact hc y hy.1 ho
      exact ((S.divided_analytic v hy.1).continuousAt.eventually (lt_mem_nhds ho')).mono
        fun _ hx _ => hx
    exact ((S.reduced_analytic v hy.1).continuousAt.eventually_ne ho).mono fun _ hx h => (hx h).elim
  filter_upwards [huv,analytic_uniform (isCompact_Icc (a := (0:ℝ)) (b := T))
    (fun _ hx => S.divided_analytic v hx.1),S.flat_divided v,h₁.eventually (lt_mem_nhds h₂)]
      with p hp ha hz hf
  apply positive_minimum (ha.mono Ioc_subset_Icc_self) hf
  intro y hy hd
  rw [S.reduced_eq hz] at hd
  exact hp y (Ioc_subset_Icc_self hy) ((mul_eq_zero.mp hd).resolve_left hy.1.ne')

theorem no_zeros (h : ∀ y : ℝ, 0 ≤ y → 2*k*v.1 + level v.2 y ≠ 0) (T : ℝ) :
    ∀ᶠ p in 𝓝 (pin v), S.number p T = 0 := by
  have ha (x : ℝ) (hx : x ∈ Icc 0 T) := (S.divided_analytic v hx.1).continuousAt
  have he (x : ℝ) (hx : x ∈ Icc 0 T) : S.divided (pin v) x ≠ 0 := by
    rw [S.outer _ hx.1]; exact h _ hx.1
  filter_upwards [zero_free_uniform isCompact_Icc ha he] with p hp
  exact zeros_eq_zero fun x hx => hp x (Ioc_subset_Icc_self hx)

end Shots

end
end SmalePugh.Proof.Match
end

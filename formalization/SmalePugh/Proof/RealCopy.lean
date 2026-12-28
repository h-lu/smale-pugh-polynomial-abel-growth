module

public import SmalePugh.Proof.MovingRoots
import Mathlib.Tactic.Linarith

/-!
# Transfer of real roots, simplicity and signs through the scaled chart
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Weight
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Cub Inverse Polynomial
open scoped ContDiff


def side (S : Set ℝ) (σ : ℝ) := {r ∈ S | 0 < σ*r}

structure Copy (p : Pair) (S : Set ℝ) (u : ℝ → ℝ) : Prop where
  nc : ¬ Center p (-1)
  inj : InjOn u S
  image : realZeros p = u '' S
  simple : ∀ r ∈ realZeros p, analyticOrderAt (D p) r = 1
  signs : ∀ x ∈ S, ∀ σ : ℝ, 0 < σ*u x ↔ 0 < σ*x

variable {p : Pair} {d R : ℝ} {g w : ℝ → ℝ} {S : Set ℝ}

theorem Control.copy (hc : Control p d R g) (hm : Moving S R g w)
    (h₀ : 0 ∈ S → D p 0 = 0) :
    Copy p S (fun x => d*w x) := by
  have hd := hc.positive
  have ht (x : ℝ) (hx : x ∈ S) :
      d*w x ∈ realZeros p ∧ analyticOrderAt (D p) (d*w x) = 1 := by
    obtain ⟨h,_,ho,_⟩ := hm.roots x hx
    have he := (hc.comparison _ h.le).trans ho
    exact ⟨order_root (hc.domain _ h.le) (he ▸ one_ne_zero),he⟩
  have hi : realZeros p = (fun x => d*w x) '' S := by
    refine Subset.antisymm ?_ (image_subset_iff.mpr fun x hx => (ht x hx).1)
    intro r hr
    have hb : |r/d| ≤ R := by
      rw [abs_div,abs_of_pos hd,div_le_iff₀ hd,mul_comm]; exact hc.small _ hr
    have he := hc.comparison (r/d) hb
    rw [mul_div_cancel₀ _ hd.ne'] at he
    have hn : analyticOrderAt g (r/d) ≠ 0 := by
      rw [← he]; exact (D_analytic p _ hr.1).analyticOrderAt_ne_zero.mpr hr.2
    obtain ⟨x,hx,hw⟩ := hm.all (r/d) hb (apply_eq_zero_of_analyticOrderAt_ne_zero hn)
    exact ⟨x,hx,by dsimp; rw [hw,mul_div_cancel₀ _ hd.ne']⟩
  refine ⟨hc.nc,fun _ hx _ hy h => hm.inj hx hy (mul_left_cancel₀ hd.ne' h),hi,?_,?_⟩
  · rw [hi]; rintro _ ⟨x,hx,rfl⟩; exact (ht _ hx).2
  intro x hx σ
  by_cases hn : x = 0
  · subst x
    have h : (0:ℝ) ∈ realZeros p := ⟨zero_mem _ _,h₀ hx⟩
    rw [hi] at h
    obtain ⟨y,hy,he⟩ := h
    have h' := (mul_eq_zero.mp he).resolve_left hd.ne'
    have hy' : y = 0 := by
      by_contra hne
      have hp := (hm.roots y hy).2.2.2 hne
      rw [h',mul_zero] at hp
      exact lt_irrefl _ hp
    subst y; simp [h']
  have hp : 0 < x * (d*w x) := by rw [mul_left_comm]; exact mul_pos hd ((hm.roots x hx).2.2.2 hn)
  have hs : 0 < x*x := mul_self_pos.mpr hn
  rw [← mul_pos_iff_of_pos_right hs,show σ * (d*w x) * (x*x) = σ*x*(x*(d*w x)) by ring,
    mul_pos_iff_of_pos_right hp]

variable {u : ℝ → ℝ}

theorem Copy.signed (h : Copy p S u) (σ : ℝ) :
    SmalePugh.signed p (-1) σ = (side S σ).encard := by
  have he : {r ∈ isolated p (-1) | 0 < σ*r} = u '' side S σ := by
    rw [noncenter_isolated h.nc]
    ext r
    by_cases hn : r = 0
    · subst r; simp only [mem_ofPred_eq,mul_zero,lt_self_iff_false,and_false,false_iff]
      rintro ⟨x,⟨hx,hs⟩,he⟩
      have hi := (h.signs x hx σ).mpr hs
      rw [he,mul_zero] at hi
      exact lt_irrefl _ hi
    rw [mem_ofPred_eq,closed_deflated hn]
    change (r ∈ realZeros p ∧ _) ↔ _
    rw [h.image]
    constructor
    · rintro ⟨⟨x,hx,rfl⟩,hr⟩
      exact ⟨x,⟨hx,(h.signs x hx σ).mp hr⟩,rfl⟩
    rintro ⟨x,⟨hx,hs⟩,rfl⟩
    exact ⟨⟨x,hx,rfl⟩,(h.signs x hx σ).mpr hs⟩
  rw [SmalePugh.signed,he]
  exact (h.inj.mono (show side S σ ⊆ S from fun _ hx => hx.1)).encard_image

theorem Copy.realizes (h : Copy p S u) {i j : ℕ}
    (hi : (side S 1).encard = i) (hj : (side S (-1)).encard = j) :
    Realizes p (-1) i j := by
  have h₁ := (h.signed 1).trans hi
  have h₂ := (h.signed (-1)).trans hj
  refine ⟨⟨h₁,h₂⟩,?_,?_,fun r hr hn => ?_⟩
  · rw [noncenter_isolated h.nc]
    exact ⟨zero_mem _ _,ret_zero _ _⟩
  · classical
    rw [count_decomposition,h₁,h₂,ite_eq_right h.nc,Nat.cast_add,Nat.cast_add,Nat.cast_one]
  exact (hyperbolic_iff_order hn).mpr ⟨hr.1,h.simple r ((closed_deflated hn).mp hr)⟩

end
end SmalePugh.Proof.Weight
end

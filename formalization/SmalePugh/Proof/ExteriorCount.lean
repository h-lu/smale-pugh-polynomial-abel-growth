module

public import SmalePugh.Proof.BothSigns
import Mathlib.Tactic.Linarith

/-!
# Counting on the entire exterior of a real interval
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Match
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open scoped unitInterval ContDiff
open Polynomial


variable {k T : ℝ} {v : Dir} {p : Point}

def exterior (q : Pair) (r : ℝ) := zeros (D q) {s ∈ realDomain q | r < |s|}

def side (q : Pair) (k T : ℝ) := {s ∈ realDomain q | k/s ∈ Ioc 0 T}

theorem zeros_le_map {f g : ℝ → ℝ} {u : ℝ → ℝ} {A B : Set ℝ}
    (hi : InjOn u A) (hm : MapsTo u A B)
    (h : ∀ x ∈ A, f x = 0 → analyticOrderAt f x ≤ analyticOrderAt g (u x)) :
    zeros f A ≤ zeros g B := by
  rw [zeros_roots]
  let X := {x ∈ A | f x = 0}
  have hx : X ⊆ A := fun _ hx => hx.1
  let e := ((hi.mono hx).bijOn_image).equiv u
  apply le_trans _ (zeros_mono g (show u '' X ⊆ B from image_subset_iff.mpr fun x hx => hm hx.1))
  change (∑' x : X, analyticOrderAt f x.val) ≤ (∑' y : u '' X, analyticOrderAt g y.val)
  rw [← e.tsum_eq]
  exact tsum_le_tsum fun x => h _ x.2.1 x.2.2

theorem Shots.order_divided (S : Shots k) {s : ℝ} (hs : s ∈ closed (pair (coords p)) (-1))
    (hy : 0 < k/s) (hd : p.2 ≠ 0) (ha : AnalyticAt ℝ (S.divided p) (k/s))
    (he : ∀ᶠ y in 𝓝 (k/s), p.2*S.divided p y = k*S.along (p,y)) :
    analyticOrderAt (D (pair (coords p))) s ≤ analyticOrderAt (S.divided p) (k/s) := by
  have h₁ : (fun y => S.value (coords p,y)) =ᶠ[𝓝 (k/s)] (fun y => (p.2/k)*S.divided p y) := by
    filter_upwards [he] with y h
    rw [div_mul_eq_mul_div,h,mul_div_cancel_left₀ _ S.ne]
    rfl
  exact (S.order hs hy).trans_eq ((analyticOrderAt_congr h₁).trans
    (constant_factor (div_ne_zero hd S.ne) ha))

theorem Shots.side_bound (S : Shots k) (v : Dir) (T : ℝ) :
    ∀ᶠ p in 𝓝 (pin v), p.2 ≠ 0 →
      zeros (D (pair (coords p))) (side (pair (coords p)) k T) ≤ S.number p T := by
  have he : ∀ᶠ p in 𝓝 (pin v), ∀ y ∈ Icc 0 T,
      ∀ᶠ t in 𝓝 y, p.2*S.divided p t = k*S.along (p,t) := by
    apply compact_uniform isCompact_Icc
    intro y hy
    filter_upwards [(S.divided_eq v hy.1).eventually_nhds] with z hz
    exact (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hz
  filter_upwards [he,analytic_uniform (isCompact_Icc (a := (0:ℝ)) (b := T))
    (fun _ hx => S.divided_analytic v hx.1)] with p hp ha hd
  refine zeros_le_map (A := side (pair (coords p)) k T) (B := Ioc 0 T) (u := fun s => k/s) ?hi (fun _ hx => hx.2) ?_
  swap
  · intro s hs hh
    have hn : s ≠ 0 := by intro e; have h := hs.2.1; simp [e] at h
    exact S.order_divided ((closed_deflated hn).mpr ⟨hs.1,hh⟩) hs.2.1 hd
      (ha _ (Ioc_subset_Icc_self hs.2)) (hp _ (Ioc_subset_Icc_self hs.2))
  · intro s _ t _ h
    simpa only [div_div_cancel₀ S.ne] using congrArg (fun z => k/z) h

theorem exterior_subset (q : Pair) (hk : 0 < k) (hT : 0 < T) :
    {s ∈ realDomain q | k/T < |s|} ⊆ side q k T ∪ side q (-k) T := by
  rintro s ⟨hs,h⟩
  have h₀ := (div_pos hk hT).trans h
  have h' : k/|s| ∈ Ioc 0 T :=
    ⟨div_pos hk h₀,((div_lt_iff₀ h₀).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hT).mp h)).le⟩
  rcases lt_or_gt_of_ne (abs_pos.mp h₀) with hn|hp
  · exact Or.inr ⟨hs,by simpa [abs_of_neg hn,div_neg,neg_div] using h'⟩
  · exact Or.inl ⟨hs,by simpa [abs_of_pos hp] using h'⟩

theorem Outer.exterior_bound {S : Shots k} {R : Shots (-k)} {n : ℕ∞}
    (ho : Outer S R v n) (hk : 0 < k) :
    ∀ᶠ T in atTop, ∀ᶠ p in 𝓝 (pin v), p.2 ≠ 0 →
      exterior (pair (coords p)) (k/T) ≤ n := by
  filter_upwards [ho,eventually_gt_atTop 0] with T hT ht
  filter_upwards [hT,S.side_bound v T,R.side_bound v T] with p hp hs hr hd
  exact (zeros_mono _ (exterior_subset _ hk ht)).trans
    ((zeros_union_le ..).trans ((add_le_add (hs hd) (hr hd)).trans hp))

end
end SmalePugh.Proof.Match
end

module

public import SmalePugh.Proof.ScalarODE

/-!
# Persistence in an open space-time tube

Clamping the state to a compact band around a reference solution gives
a bounded Lipschitz extension. On the selected family of solutions the
clamp is inactive, also at the endpoints.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal
namespace SmalePugh.Proof.Scalar
open Support Support.Planar
public section

variable {F : RHS} {a b r s ρ : ℝ} {x : ℝ → ℝ} {U : Set (ℝ × ℝ)}

theorem lipschitz_on_compact (hF : AnalyticOnNhd ℝ (Function.uncurry F) U)
    {C : Set (ℝ × ℝ)} (hc : IsCompact C) (hs : C ⊆ U) :
    ∃ L, LipschitzOnWith L (Function.uncurry F) C := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc
  intro z hz
  obtain ⟨L,V,hV,h⟩ := ((hF z (hs hz)).contDiffAt (n := 1)).exists_lipschitzOnWith
  exact ⟨L,V,mem_nhdsWithin_of_mem_nhds hV,h⟩

theorem band (hU : IsOpen U) (hx : ContinuousOn x (Icc a b))
    (hs : ∀ t ∈ Icc a b, (t,x t) ∈ U) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ C, IsCompact C ∧ C ⊆ U ∧
      ∀ t ∈ Icc a b, ∀ y ∈ closedBall (x t) ρ, (t,y) ∈ C := by
  let p := fun t => (t,x t)
  have hc : IsCompact (p '' Icc a b) :=
    isCompact_Icc.image_of_continuousOn (continuousOn_id.prodMk hx)
  obtain ⟨ρ,hρ,h⟩ := hc.exists_cthickening_subset_open hU (image_subset_iff.mpr (fun t => hs t))
  refine ⟨ρ,hρ,_,hc.cthickening,h,fun t ht y hy => ?_⟩
  apply closedBall_subset_cthickening (mem_image_of_mem p ht) ρ
  rw [mem_closedBall,Prod.dist_eq]
  exact max_le (by simp [p,hρ.le]) hy

theorem bounded_extension (hF : AnalyticOnNhd ℝ (Function.uncurry F) U)
    (hU : IsOpen U) (hx : ContinuousOn x (Icc a b)) (hs : ∀ t ∈ Icc a b, (t,x t) ∈ U) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ G K, Regular G a b K ∧
      ∀ t ∈ Icc a b, ∀ y, dist y (x t) ≤ ρ → (t,y) ∈ U ∧ G t y = F t y := by
  obtain ⟨ρ,hρ,C,hc,hcu,hy⟩ := band hU hx hs
  obtain ⟨L,hL⟩ := lipschitz_on_compact hF hc hcu
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn hL.continuousOn
  let p : ℝ → ℝ → ℝ := fun t y => min (max y (x t-ρ)) (x t+ρ)
  let G := fun t y => F t (p t y)
  have hp (t y) : p t y ∈ closedBall (x t) ρ := by
    rw [Real.closedBall_eq_Icc]
    exact ⟨le_min (le_max_right _ _) (by linarith),min_le_right _ _⟩
  have hm (t) (ht : t ∈ Icc a b) (y) : (t,p t y) ∈ C := hy t ht _ (hp t y)
  refine ⟨ρ,hρ,G,L,⟨?_,?_,M.toNNReal,?_⟩,?_⟩
  · intro t ht
    have h : LipschitzWith 1 (p t) := (LipschitzWith.id.max_const _).min_const _
    apply LipschitzWith.of_dist_le_mul
    intro v w
    refine (hL.dist_le_mul _ (hm t ht v) _ (hm t ht w)).trans
      (mul_le_mul_of_nonneg_left ?_ L.coe_nonneg)
    simp only [Prod.dist_eq,dist_self,max_eq_right dist_nonneg]
    simpa only [NNReal.coe_one,one_mul] using h.dist_le_mul v w
  · intro y
    have h : ContinuousOn (fun t => p t y) (Icc a b) :=
      (continuousOn_const.sup (hx.sub continuousOn_const)).inf (hx.add continuousOn_const)
    exact hL.continuousOn.comp (continuousOn_id.prodMk h) (fun t ht => hm t ht y)
  · exact fun t ht y => (hM _ (hm t ht y)).trans (Real.le_coe_toNNReal M)
  · intro t ht y hdist
    have h' : y ∈ closedBall (x t) ρ := hdist
    refine ⟨hcu (hy t ht y h'),?_⟩
    rw [Real.closedBall_eq_Icc] at h'
    simp [G,p,max_eq_left h'.1,min_eq_left h'.2]

theorem shifted_endpoints (hU : IsOpen U) (hF : AnalyticOnNhd ℝ (Function.uncurry F) U)
    (hr : EndAt F U r r) :
    ∃ T : ℝ × ℝ → ℝ, Continuous T ∧ T (r,0) = r ∧ StrictMono (fun δ => T (r,δ)) ∧
      ∀ᶠ z in 𝓝 (r,0), EndAt (shift F z.2) U z.1 (T z) := by
  obtain ⟨x,hx,h₁,hxu⟩ := hr
  obtain ⟨ρ,hρ,G,K,hG,hg⟩ :=
    bounded_extension hF hU (on_segment zero_le_one hx).1 hxu
  have hxg : Follows (shift G 0) 0 1 r x := by
    rw [shift_zero]
    refine ⟨hx.1,hx.2.1,fun t ht => ?_⟩
    rw [(hg _ ((uIcc_of_le (zero_le_one (α := ℝ))) ▸ ht) _ ((dist_self _).le.trans hρ.le)).2]
    exact hx.2.2 t ht
  obtain ⟨X,hX,hc⟩ := hG.family zero_le_one
  have hi := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  refine ⟨fun z => X z 1,hc 1 hi,?_,fun δ γ hd =>
    forced_lt zero_lt_one hd (hX (r,δ)) (hX (r,γ)),?_⟩
  · have h := shift_bound hG (hX (r,0)) hxg 1 hi
    simp only [dist_self,gronwallBound_ε0_δ0,dist_le_zero] at h
    exact h.trans h₁
  · filter_upwards [small_error K (1-0) r 0 hρ] with z hz
    have hm (t) (ht : t ∈ Icc (0:ℝ) 1) := hg t ht (X z t)
      ((shift_bound hG (hX z) hxg t ht).trans hz.le)
    refine ⟨X z,⟨(hX z).1,(hX z).2.1,fun t ht => ?_⟩,rfl,fun t ht => (hm t ht).1⟩
    have h := (hX z).2.2 t ht
    rw [shift,(hm t ((uIcc_of_le (zero_le_one (α := ℝ))) ▸ ht)).2] at h
    exact h

end
end SmalePugh.Proof.Scalar
end

module

public import SmalePugh.Proof.Tubes
public import SmalePugh.Proof.IntegralStability

/-!
# Time dependent equations on compact bands

The required Lipschitz bound is only in the state variable. The time
dependence may include a continuous weight with no bounded derivative.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal
namespace SmalePugh.Proof
open Support
@[expose] public section

theorem filter_uniform {ι X : Type} [TopologicalSpace X] {l : Filter ι} {K : Set X}
    (hk : IsCompact K) {P : ι → X → Prop}
    (h : ∀ x ∈ K, ∀ᶠ z in l ×ˢ 𝓝 x, P z.1 z.2) :
    ∀ᶠ i in l, ∀ x ∈ K, P i x := by
  obtain ⟨A,hA,B,hB,hs⟩ := Filter.mem_prod_iff.mp
    (hk.mem_prod_nhdsSet_of_forall (l := l) (s := {z | P z.1 z.2}) h)
  filter_upwards [hA] with i hi x hx
  exact hs (show (i,x) ∈ A ×ˢ B from ⟨hi,subset_of_mem_nhdsSet hB hx⟩)

namespace Scalar
variable {F G : RHS} {C : Set (ℝ × ℝ)} {x : ℝ → ℝ} {a b r : ℝ}

def RegularOn (F : RHS) (C : Set (ℝ × ℝ)) : Prop :=
  ContinuousOn (Function.uncurry F) C ∧ ∃ K : ℝ≥0, ∀ t u v, (t,u) ∈ C → (t,v) ∈ C →
    dist (F t u) (F t v) ≤ K * dist u v

theorem regular_c1 (hc : IsCompact C)
    (h : ∀ z ∈ C, ContDiffAt ℝ 1 (Function.uncurry F) z) : RegularOn F C := by
  have hl : LocallyLipschitzOn C (Function.uncurry F) := by
    intro z hz
    obtain ⟨K,U,hU,hK⟩ := (h _ hz).exists_lipschitzOnWith
    exact ⟨K,U,mem_nhdsWithin_of_mem_nhds hU,hK⟩
  obtain ⟨K,hK⟩ := hl.exists_lipschitzOnWith_of_compact hc
  refine ⟨hK.continuousOn,K,fun t u v hu hv => ?_⟩
  simpa only [Prod.dist_eq,dist_self,max_eq_right dist_nonneg] using! hK.dist_le_mul _ hu _ hv

theorem regular_const {f : ℝ → ℝ} (h : Continuous f) :
    RegularOn (fun t _ => f t) C :=
  ⟨(h.comp continuous_fst).continuousOn,0,fun _ _ _ _ _ => by simp⟩

theorem RegularOn.add (h : RegularOn F C) (h' : RegularOn G C) :
    RegularOn (fun t u => F t u + G t u) C := by
  obtain ⟨hf,K,hK⟩ := h
  obtain ⟨hg,L,hL⟩ := h'
  refine ⟨hf.add hg,K+L,fun t u v hu hv => ?_⟩
  rw [NNReal.coe_add,add_mul]
  exact (dist_add_add_le _ _ _ _).trans (add_le_add (hK t u v hu hv) (hL t u v hu hv))

theorem RegularOn.weight (h : RegularOn F C) (hc : IsCompact C) {w : ℝ → ℝ}
    (hw : Continuous w) : RegularOn (fun t u => w t * F t u) C := by
  obtain ⟨hf,K,hK⟩ := h
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn (hw.comp continuous_fst).continuousOn
  refine ⟨(hw.comp continuous_fst).continuousOn.mul hf,B.toNNReal*K,fun t u v hu hv => ?_⟩
  rw [NNReal.coe_mul,mul_assoc,dist_eq_norm,← mul_sub,norm_mul]
  exact mul_le_mul ((hB _ hu).trans (Real.le_coe_toNNReal B)) (hK t u v hu hv)
    (norm_nonneg _) B.toNNReal.coe_nonneg

def clip (x : ℝ → ℝ) (r t u : ℝ) := min (max u (x t-r)) (x t+r)
def clamped (x : ℝ → ℝ) (r : ℝ) (F : RHS) : RHS := fun t y => F t (clip x r t y)

theorem clip_mem (hr : 0 ≤ r) (x : ℝ → ℝ) (t u : ℝ) :
    clip x r t u ∈ closedBall (x t) r := by
  rw [Real.closedBall_eq_Icc]
  exact ⟨le_min (le_max_right _ _) (by linarith),min_le_right _ _⟩

theorem clamp_eq {t u : ℝ} (h : dist u (x t) ≤ r) :
    clamped x r F t u = F t u := by
  have h' : u ∈ closedBall (x t) r := h
  rw [Real.closedBall_eq_Icc] at h'
  simp [clamped,clip,max_eq_left h'.1,min_eq_left h'.2]

theorem RegularOn.clamp (h : RegularOn F C) (hc : IsCompact C)
    (hx : ContinuousOn x (Icc a b)) (hr : 0 ≤ r)
    (hs : ∀ t ∈ Icc a b, ∀ u ∈ closedBall (x t) r, (t,u) ∈ C) :
    ∃ K, Regular (clamped x r F) a b K := by
  obtain ⟨hf,K,hK⟩ := h
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn hf
  have hm (t) (ht : t ∈ Icc a b) (y) := hs _ ht _ (clip_mem hr x t y)
  refine ⟨K,fun t ht => ?_,fun y => ?_,M.toNNReal,fun t ht y => ?_⟩
  · have hl : LipschitzWith 1 (clip x r t) := (LipschitzWith.id.max_const _).min_const _
    refine LipschitzWith.of_dist_le_mul fun u v => (hK _ _ _ (hm t ht u) (hm t ht v)).trans
      (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
    simpa only [NNReal.coe_one,one_mul] using hl.dist_le_mul u v
  · have hu : ContinuousOn (fun t => clip x r t y) (Icc a b) :=
      (continuousOn_const.sup (hx.sub continuousOn_const)).inf (hx.add continuousOn_const)
    exact hf.comp (continuousOn_id.prodMk hu) (fun t ht => hm t ht y)
  · exact (hM _ (hm t ht y)).trans (Real.le_coe_toNNReal M)

end Scalar
end
end SmalePugh.Proof
end

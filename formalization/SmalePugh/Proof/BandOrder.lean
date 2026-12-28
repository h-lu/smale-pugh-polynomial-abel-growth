module

public import SmalePugh.Proof.Tracking

/-!
# Strict comparison of two paths in a common regular tube
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Scalar
open Support Support.Planar
public section

variable {F : RHS} {U : Set (ℝ × ℝ)} {x y : ℝ → ℝ} {a b r s : ℝ}

theorem ordered_paths (h : ∀ C, IsCompact C → C ⊆ U → RegularOn F C)
    (hab : a ≤ b) (hx : Follows F a b r x) (hy : Follows F a b s y)
    (hu : ∀ t ∈ Icc a b, (t,x t) ∈ U) (hv : ∀ t ∈ Icc a b, (t,y t) ∈ U)
    (hrs : r < s) : x b < y b := by
  let K := (fun t => (t,x t)) '' Icc a b ∪ (fun t => (t,y t)) '' Icc a b
  have hc := (on_segment hab hx).1
  have hc' := (on_segment hab hy).1
  have hk : IsCompact K := (isCompact_Icc.image_of_continuousOn
    (continuousOn_id.prodMk hc)).union
      (isCompact_Icc.image_of_continuousOn (continuousOn_id.prodMk hc'))
  have hs : K ⊆ U := union_subset (image_subset_iff.mpr (fun t => hu t))
    (image_subset_iff.mpr (fun t => hv t))
  obtain ⟨_,L,hL⟩ := h K hk hs
  by_contra! he
  have hneg : (x-y) a ≤ 0 := sub_nonpos.mpr (by rw [hx.1,hy.1]; exact hrs.le)
  obtain ⟨t,ht,ht'⟩ := intermediate_value_Icc hab (hc.sub hc')
    (show (0:ℝ) ∈ Icc ((x-y) a) ((x-y) b) from ⟨hneg,sub_nonneg.mpr he⟩)
  have hsub : Ioc a t ⊆ Icc a b := fun _ h => ⟨h.1.le,h.2.trans ht.2⟩
  have hD (u) (hu : u ∈ Ioc a t) : Icc a b ∈ 𝓝[≤] u :=
    mem_of_superset (Icc_mem_nhdsLE hu.1) (Icc_subset_Icc_right (hu.2.trans ht.2))
  have hl (u) (_ : u ∈ Ioc a t) : LipschitzOnWith L (F u) {z | (u,z) ∈ K} :=
    LipschitzOnWith.of_dist_le_mul fun v hv w hw => hL u v w hv hw
  have hxy := ODE_solution_unique_of_mem_Icc_left hl
    (hc.mono (Icc_subset_Icc_right ht.2))
    (fun u hu => ((on_segment hab hx).2 u (hsub hu)).mono_of_mem_nhdsWithin (hD u hu))
    (fun u hu => Or.inl (mem_image_of_mem _ (hsub hu)))
    (hc'.mono (Icc_subset_Icc_right ht.2))
    (fun u hu => ((on_segment hab hy).2 u (hsub hu)).mono_of_mem_nhdsWithin (hD u hu))
    (fun u hu => Or.inr (mem_image_of_mem _ (hsub hu)))
    (sub_eq_zero.mp ht')
  exact hrs.ne (hx.1.symm.trans ((hxy (left_mem_Icc.mpr ht.1)).trans hy.1))

theorem bracket_order {I : ℝ × ℝ} {T : ℝ → ℝ} (h : ∀ C, IsCompact C → C ⊆ U → RegularOn F C)
    (ht : ScalarBracket F U I T) : StrictMonoOn T (Icc I.1 I.2) := by
  intro r hr s hs hrs
  obtain ⟨x,hx,h₁,hu⟩ := ht.2 r hr
  obtain ⟨y,hy,h₂,hv⟩ := ht.2 s hs
  rw [← h₁,← h₂]
  exact ordered_paths h zero_le_one hx hy hu hv hrs

end
end SmalePugh.Proof.Scalar
end

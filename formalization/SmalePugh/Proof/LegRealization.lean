module

public import SmalePugh.Proof.LegFlight

/-!
# Reconstruction of either leg in the exact strip coordinates
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Compress.Design
open Support Support.Flow Support.Lens Support.Compression Support.Planar
@[expose] public section

variable (D : Design) {o : Bool} {σ e δ s a ε : ℝ} {f g : BiPoly} {y h : ℝ → ℝ}

theorem track_height (hη : 0 < D.η) (hσ : σ ∈ signs) (he : 0 < e) (hδ : Small δ)
    (hs : D.Safe σ o e δ s (y s)) :
    H D.m D.η e (D.track σ o e δ y s) = y s := by
  rw [track,D.place_H (D.G_pos hη (time_inside hδ o s).1.le).ne',
    branchU_F hσ hs.1,mul_div_cancel_left₀ _ he.ne']

theorem track_direction (hη : 0 < D.η) (hσ : σ ∈ signs) (he : 0 < e) (hδ : Small δ)
    (hf : D.realizes e δ f g) (hs : D.Safe σ o e δ s (y s)) :
    0 < turnSign o * (σ * (field f g (D.track σ o e δ y s)).1) := by
  rw [track,D.field_first hη hf (time_inside hδ o s),mul_left_comm σ,mul_left_comm (turnSign o)]
  exact mul_pos (D.J_pos hη (time_inside hδ o s)) (D.X_signed hσ he hs)

theorem realize_leg (hη : 0 < D.η) (hσ : σ ∈ signs) (he : 0 < e) (hδ : Small δ)
    (hf : D.realizes e δ f g) (hy : Follows (D.motion σ o e δ) 0 1 a y)
    (hs : ∀ s ∈ Icc (0:ℝ) 1, D.Safe σ o e δ s (y s))
    (ht : ∀ s ∈ Icc (0:ℝ) 1, |y s-h (time o δ s)| < ε ∧ (o = true → 0 < σ*y s)) :
    Leg f g D.m D.η e δ σ a ε o h := by
  let w := fun s => D.pace σ o e δ s (y s)*phaseD s
  have hc : ContinuousOn w (Icc (0:ℝ) 1) :=
    (D.pace_cont hη hσ he hδ (Scalar.on_segment zero_le_one hy).1 hs).mul phaseD_cont.continuousOn
  have hn (s) (h : s ∈ Icc (0:ℝ) 1) : 0 ≤ w s :=
    mul_nonneg (D.pace_pos hη hσ he hδ (hs _ h)).le (phaseD_nonneg h)
  have hp (s) (h : s ∈ Ioo (0:ℝ) 1) : 0 < w s :=
    mul_pos (D.pace_pos hη hσ he hδ (hs _ (Ioo_subset_Icc_self h))) (phaseD_pos h)
  obtain ⟨T,hT,z,hz,h₀,h₁,hz'⟩ := flight_clock zero_lt_one hc hn hp
    (fun s h => D.track_deriv hη hσ he hδ hf hy h (hs _ h))
  have hzero := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  refine ⟨T,hT,z,hz,?_,?_,?_,fun u hu => ?_⟩
  · rw [h₀]; exact time_start o δ
  · rw [h₀,D.track_height hη hσ he hδ (hs 0 hzero),hy.1]
  · rw [h₁]; exact time_end o δ
  · obtain ⟨s,hs',hsu,_⟩ := hz' u hu
    dsimp only
    rw [hsu,D.track_height hη hσ he hδ (hs s hs')]
    refine ⟨time_range hδ o s,(ht s hs').1,?_,?_⟩
    · rw [track,D.ratio (D.G_pos hη (time_inside hδ o s).1.le).ne']
      exact branchU_near hσ (hs s hs').1
    · have hd := D.track_direction hη hσ he hδ hf (hs s hs')
      split
      next h =>
        rw [turnSign,ite_eq_left h,neg_one_mul,neg_pos] at hd
        exact ⟨(ht s hs').2 h,hd⟩
      next h =>
        rw [turnSign,ite_eq_right h,one_mul] at hd
        exact hd

end
end SmalePugh.Proof.Compress.Design
end

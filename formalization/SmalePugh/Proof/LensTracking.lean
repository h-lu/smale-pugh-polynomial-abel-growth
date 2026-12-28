module

public import SmalePugh.Proof.LensRegular

/-!
# A uniform tracking lemma for both height scales
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Lens.Frame
open Support Support.Flow Support.Lens
@[expose] public section

variable (A : Frame) {ι : Type} {l : Filter ι} {E B u : ι → ℝ}
  {b κ s : ℝ}

theorem motion_limit {S Y : ι → ℝ} (hs : Tendsto S l (𝓝 s))
    (hc : Tendsto (fun i => B i + E i * Y i) l (𝓝 b))
    (hκ : Tendsto (fun i => E i / (B i + E i * Y i)) l (𝓝 κ))
    (hB : ∀ᶠ i in l, 0 < B i + E i * Y i)
    (hm : b ∈ Ico 0 (peak A.α)) (hb : b = 0 ∨ κ = 0) (hn : 1-κ*A.M ≠ 0) :
    (∀ᶠ i in l, A.valid (B i) (E i) (S i) (Y i)) ∧
      Tendsto (fun i => A.motion (B i) (E i) (S i) (Y i)) l (𝓝 (A.drive s b κ)) := by
  have hu := hc.eventually (gt_mem_nhds hm.2)
  have ht := (tendsto_const_nhds (x := (1:ℝ))).sub (hκ.mul_const A.M)
  obtain ⟨hd,h⟩ := A.drive_limit hs hc hκ ((hB.and hu).mono fun _ h => ⟨h.1.le,h.2⟩) hm hb hn
  refine ⟨?_,h⟩
  filter_upwards [hB,hu,hd,ht.eventually_ne hn] with i hi hi' hd hn'
  exact ⟨⟨hi,hi'⟩,hn',hd⟩

theorem follow_limit {r ε : ℝ} {F : Scalar.RHS} {x : ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hx : Follows F 0 3 r x) (hu : IsOpen U) (hs : ∀ t ∈ Icc (0:ℝ) 3, (t,x t) ∈ U)
    (hF : ∀ C, IsCompact C → C ⊆ U → Scalar.RegularOn F C)
    (hf : ContinuousOn (Function.uncurry F) U)
    (hlim : ∀ z ∈ U, (∀ᶠ w in l ×ˢ 𝓝 z, A.valid (B w.1) (E w.1) w.2.1 w.2.2) ∧
      Tendsto (fun w => A.motion (B w.1) (E w.1) w.2.1 w.2.2) (l ×ˢ 𝓝 z) (𝓝 (F z.1 z.2)))
    (hr : Tendsto u l (𝓝 r)) (hε : 0 < ε) :
    ∀ᶠ i in l, ∃ y, Follows (A.motion (B i) (E i)) 0 3 (u i) y ∧
      ∀ t ∈ Icc (0:ℝ) 3, dist (y t) (x t) < ε ∧ (t,y t) ∈ U ∧
        A.valid (B i) (E i) t (y t) := by
  refine Scalar.track_limit (by norm_num) hx hu hs hF hf ?_ hlim hr hε
  intro C hc hsub
  have he : ∀ᶠ i in l, ∀ z ∈ C, A.valid (B i) (E i) z.1 z.2 :=
    filter_uniform hc (fun z hz => (hlim z (hsub hz)).1)
  exact he.mono fun _ h => A.motion_regular hc h

theorem high_limit {y : ℝ} (hb : b ∈ Ioo 0 (peak A.α)) (hc : Tendsto B l (𝓝 b))
    (he : Tendsto E l (𝓝 0)) {S Y : ι → ℝ} (hs : Tendsto S l (𝓝 s)) (hy : Tendsto Y l (𝓝 y)) :
    (∀ᶠ i in l, A.valid (B i) (E i) (S i) (Y i)) ∧
      Tendsto (fun i => A.motion (B i) (E i) (S i) (Y i)) l (𝓝 (A.drive s b 0)) := by
  have ht := hc.add (he.mul hy)
  rw [zero_mul,add_zero] at ht
  have hk := he.div ht hb.1.ne'
  rw [zero_div] at hk
  exact A.motion_limit hs ht hk (ht.eventually (lt_mem_nhds hb.1))
    (Ioo_subset_Ico_self hb) (Or.inr rfl) (by simp)

def low (s y : ℝ) := speed (s-1) * target A.p A.pos A.α A.M (ramp (s-1)) y

theorem low_limit {y : ℝ} (hy : 0 < y) (hm : y ≠ A.M)
    (he : Tendsto E l (𝓝[>] 0)) {S Y : ι → ℝ} (hs : Tendsto S l (𝓝 s))
    (hu : Tendsto Y l (𝓝 y)) :
    (∀ᶠ i in l, A.valid 0 (E i) (S i) (Y i)) ∧
      Tendsto (fun i => A.motion 0 (E i) (S i) (Y i)) l (𝓝 (A.low s y)) := by
  obtain ⟨he,hpos⟩ := tendsto_nhdsWithin_iff.mp he
  have ht : Tendsto (fun i => 0+E i * Y i) l (𝓝 0) := by simpa using he.mul hu
  have hk : Tendsto (fun i => E i/(0+E i * Y i)) l (𝓝 y⁻¹) := by
    apply (hu.inv₀ hy.ne').congr'
    filter_upwards [hpos] with i hi
    have hne := (show 0 < E i from hi).ne'
    rw [zero_add,div_mul_eq_div_div,div_self hne,one_div]
  have hn : 1-y⁻¹*A.M ≠ 0 := by
    rw [show 1-y⁻¹*A.M = (y-A.M)/y by field_simp]
    exact div_ne_zero (sub_ne_zero.mpr hm) hy.ne'
  have hp : ∀ᶠ i in l, 0 < 0+E i*Y i := by
    filter_upwards [hpos,hu.eventually (lt_mem_nhds hy)] with i hi hj
    rw [zero_add]; exact mul_pos hi hj
  have h := A.motion_limit (B := fun _ => 0) hs ht hk hp (left_mem_Ico.mpr
    (peak_pos A.positive)) (Or.inl rfl) hn
  rwa [A.drive_zero,A.edgeLaw_target _ hy hm] at h

end
end SmalePugh.Proof.Lens.Frame
end

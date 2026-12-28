module

public import SmalePugh.Proof.LensPassage
public import SmalePugh.Proof.BandOrder

/-!
# The reference equation on the full angular interval
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Lens.Frame
open Support Support.Lens Support.Flow Support.Planar
@[expose] public section

variable (A : Frame)

def f₀ (t : ℝ) := if A.pos then -(k t ^ A.α)*A.p.2.eval t else -A.p.2.eval t
def f₁ (t : ℝ) := if A.pos then -(k t ^ (2*A.α))*A.p.1.eval t else -A.p.1.eval t

theorem target_eq (t y : ℝ) :
    target A.p A.pos A.α A.M t y = A.f₀ t + A.f₁ t * (y-A.M)⁻¹ := by
  rw [target,f₀,f₁]
  split
  next h => rw [A.unshifted h,sub_zero,div_eq_mul_inv]; ring
  next => rw [reciprocal,div_eq_mul_inv]; ring

theorem f₀_cont : Continuous A.f₀ := by
  unfold f₀
  split
  · exact (weight_cont A.positive.le).neg.mul A.p.2.continuous
  · exact A.p.2.continuous.neg

theorem f₁_cont : Continuous A.f₁ := by
  unfold f₁
  split
  · exact (weight_cont (mul_nonneg two_pos.le A.positive.le)).neg.mul A.p.1.continuous
  · exact A.p.1.continuous.neg

variable {l u r : ℝ} {C : Set (ℝ × ℝ)} {x : ℝ → ℝ}

theorem nonpole (hM : A.M ∉ Icc l u) {y : ℝ} (hy : y ∈ Ioo l u) : y ≠ A.M :=
  fun h => hM (h ▸ Ioo_subset_Icc_self hy)

theorem reference_regular (hM : A.M ∉ Icc l u) (hc : IsCompact C)
    (hs : C ⊆ univ ×ˢ Ioo l u) {f : ℝ → ℝ} (hf : Continuous f) :
    Scalar.RegularOn (fun t y => target A.p A.pos A.α A.M (f t) y) C := by
  have h : Scalar.RegularOn (fun _ y => (y-A.M)⁻¹) C := by
    apply Scalar.regular_c1 hc
    intro z hz
    exact (contDiffAt_snd.sub contDiffAt_const).inv
      (sub_ne_zero.mpr (A.nonpole hM (hs hz).2))
  simp only [target_eq]
  exact (Scalar.regular_const (A.f₀_cont.comp hf)).add (h.weight hc (A.f₁_cont.comp hf))

theorem low_regular (hM : A.M ∉ Icc l u) (hc : IsCompact C)
    (hs : C ⊆ univ ×ˢ Ioo l u) : Scalar.RegularOn A.low C :=
  (A.reference_regular hM hc hs (ramp_C1.continuous.comp
    (continuous_id'.sub continuous_const))).weight hc
      (speed_cont.comp (continuous_id'.sub continuous_const))

theorem low_cont (hM : A.M ∉ Icc l u) : ContinuousOn (Function.uncurry A.low)
    (univ ×ˢ Ioo l u) := by
  unfold Function.uncurry low
  simp only [target_eq]
  have ht : Continuous (fun z : ℝ × ℝ => ramp (z.1-1)) :=
    ramp_C1.continuous.comp (continuous_fst.sub continuous_const)
  have hw : Continuous (fun z : ℝ × ℝ => speed (z.1-1)) :=
    speed_cont.comp (continuous_fst.sub continuous_const)
  exact hw.continuousOn.mul ((A.f₀_cont.comp ht).continuousOn.add
    ((A.f₁_cont.comp ht).continuousOn.mul
      ((continuous_snd.sub continuous_const).continuousOn.inv₀
        (fun _ hz => sub_ne_zero.mpr (A.nonpole hM hz.2)))))

def along (x : ℝ → ℝ) (s : ℝ) := x (ramp (s-1))

theorem low_follows (hx : Follows (target A.p A.pos A.α A.M) 0 1 r x) :
    Follows A.low 0 3 r (along x) := by
  let t := fun s => ramp (s-1)
  have h : MapsTo t (Icc (0:ℝ) 3) (Icc 0 1) := fun _ _ => ramp_mem _
  have hd (s : ℝ) : HasDerivAt t (speed (s-1)) s := (ramp_deriv _).comp_sub_const s 1
  obtain ⟨hc,hx'⟩ := Scalar.on_segment zero_le_one hx
  unfold Follows
  rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 3)]
  exact ⟨by rw [along,ramp_left (by norm_num),hx.1],
    hc.comp (fun s _ => (hd s).continuousAt.continuousWithinAt) h,fun s hs =>
      (hx' _ (h hs)).scomp s (hd _).hasDerivWithinAt h⟩

theorem low_track {ε : ℝ} (hl : 0 < l) (hM : A.M ∉ Icc l u)
    (hx : Follows (target A.p A.pos A.α A.M) 0 1 r x)
    (hu : ∀ t ∈ Icc (0:ℝ) 1, (t,x t) ∈ univ ×ˢ Ioo l u)
    (hε : 0 < ε) :
    ∀ᶠ z : ℝ × ℝ in 𝓝[>] 0 ×ˢ 𝓝 r,
      ∃ y, Follows (A.motion 0 z.1) 0 3 z.2 y ∧
        ∀ s ∈ Icc (0:ℝ) 3, dist (y s) (along x s) < ε ∧
          (s,y s) ∈ univ ×ˢ Ioo l u ∧ A.valid 0 z.1 s (y s) := by
  refine A.follow_limit (B := fun _ => 0) (E := Prod.fst) (A.low_follows hx)
    (isOpen_univ.prod isOpen_Ioo)
    (fun s _ => ⟨trivial,(hu _ (ramp_mem _)).2⟩)
    (fun _ => A.low_regular hM) (A.low_cont hM) ?_ tendsto_snd hε
  intro z hz
  rw [nhds_prod_eq] -- the two time and state projections
  exact A.low_limit (hl.trans hz.2.1) (A.nonpole hM hz.2) (tendsto_fst.comp tendsto_fst)
    (tendsto_fst.comp tendsto_snd) (tendsto_snd.comp tendsto_snd)

end
end SmalePugh.Proof.Lens.Frame
end

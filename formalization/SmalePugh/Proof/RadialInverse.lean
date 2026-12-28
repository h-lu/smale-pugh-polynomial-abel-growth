module

public import SmalePugh.Proof.RadialLevel

/-!
# Joint continuity through height zero and regularity inside the lens
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof
public section

theorem tendsto_compact_graph {ι E F G : Type} [TopologicalSpace E]
    [TopologicalSpace F] [TopologicalSpace G] {l : Filter ι}
    {K : Set F} (hK : IsCompact K) {x : ι → E} {a : E} (hx : Tendsto x l (𝓝 a))
    {y : ι → F} (hy : ∀ᶠ i in l, y i ∈ K)
    {P : E × F → Prop} (hp : ∀ᶠ i in l, P (x i,y i))
    {f : E × F → G} {b : G}
    (h : ∀ u ∈ K, (P (a,u) → ContinuousAt f (a,u) ∧ f (a,u) = b) ∧
      (¬ P (a,u) → ∀ᶠ z in 𝓝 (a,u), ¬ P z)) :
    Tendsto (fun i => f (x i,y i)) l (𝓝 b) := by
  apply tendsto_nhds.mpr
  intro U hU hb
  have hu : ∀ᶠ v in 𝓝 a, ∀ u ∈ K, P (v,u) → f (v,u) ∈ U := by
    apply compact_uniform hK
    intro u hu
    by_cases he : P (a,u)
    · obtain ⟨hc,hb'⟩ := (h u hu).1 he
      exact (hc.eventually (hU.eventually_mem (hb' ▸ hb))).mono fun _ h _ => h
    · exact ((h u hu).2 he).mono fun _ hn hc => (hn hc).elim
  filter_upwards [hx.eventually hu,hy,hp] with i hi hi' hi''
  exact hi _ hi' hi''

namespace Lens
open Support Support.Lens Support.Flow

variable {α c : ℝ}

theorem radius_cont (hα : 0 < α) :
    ContinuousOn (Function.uncurry (radius α)) (univ ×ˢ Icc 0 (peak α)) := by
  let P (z : (ℝ × ℝ) × ℝ) := level α (ray α z.1.1 z.2) = z.1.2
  have he : IsClosed {z | P z} :=
    isClosed_eq ((level_cont hα.le).comp ((ray_C1 α).continuous.comp
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))
        (continuous_snd.comp continuous_fst)
  intro z hz
  refine tendsto_compact_graph (isCompact_Icc (a := 0) (b := 1)) (x := id)
    (a := z) (tendsto_id.mono_left nhdsWithin_le_nhds) (y := Function.uncurry (radius α))
    (P := P) (f := Prod.snd) ?_ ?_ ?_
  · exact eventually_mem_nhdsWithin.mono fun v hv => (radius_spec hα v.1 hv.2).1
  · exact eventually_mem_nhdsWithin.mono fun v hv => (radius_spec hα v.1 hv.2).2
  · intro u hu
    exact ⟨fun h => ⟨continuousAt_snd,(radius_unique hα (s := z.1) (c := z.2) hu h).symm⟩,
      fun hn => he.isOpen_compl.eventually_mem hn⟩

theorem point_cont (hα : 0 < α) :
    ContinuousOn (Function.uncurry (point α)) (univ ×ˢ Icc 0 (peak α)) :=
  (ray_C1 α).continuous.comp_continuousOn
    (continuous_fst.continuousOn.prodMk (radius_cont hα))

theorem level_smooth {x : Plane} (hz : x.2 ≠ 0) : ContDiffAt ℝ 1 (level α) x := by
  unfold level k
  apply ContDiffAt.mul (contDiffAt_snd.rpow_const_of_ne hz)
  fun_prop

theorem radius_smooth (hα : 0 < α) (s : ℝ) (hc : c ∈ Ioo 0 (peak α)) :
    ContDiffAt ℝ 1 (Function.uncurry (radius α)) (s,c) := by
  let r := radius α s c
  have hr : r ∈ Ioo (0:ℝ) 1 := radius_mem hα s hc
  have hx := point_inside hα s hc
  let F := fun z : (ℝ × ℝ) × ℝ => level α (ray α z.1.1 z.2) - z.1.2
  have hf : ContDiffAt ℝ 1 F ((s,c),r) := by
    have hd : ContDiffAt ℝ 1 (fun z : (ℝ × ℝ) × ℝ => ray α z.1.1 z.2) ((s,c),r) :=
      (ray_C1 α).contDiffAt.comp _ ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
    exact ((level_smooth (α := α) hx.2.1.ne').comp ((s,c),r) (f := fun z : (ℝ × ℝ) × ℝ => ray α z.1.1 z.2) hd).sub (contDiffAt_snd.comp _ contDiffAt_fst)
  let d := -((point α s c).2^(α-1))*D α (point α s c)/r
  have hd : HasDerivAt (fun u => F ((s,c),u)) d r := (radial_deriv hα s hr).sub_const c
  have hn : d ≠ 0 := div_ne_zero (mul_ne_zero (neg_ne_zero.mpr
    (Real.rpow_pos_of_pos hx.2.1 _).ne') (D_pos hα hx (point_ne hα s (Ioo_subset_Ico_self hc))).ne')
    hr.1.ne'
  have hb : Function.Bijective (fderiv ℝ (fun u => F ((s,c),u)) r) := by
    rw [hd.hasFDerivAt.fderiv]
    exact ⟨fun _ _ h => mul_right_cancel₀ hn h,fun y => ⟨y/d,div_mul_cancel₀ _ hn⟩⟩
  obtain ⟨g,hg,h₀,hg'⟩ := implicit_section hf one_ne_zero hb
  apply hg.congr_of_eventuallyEq
  have he : F ((s,c),r) = 0 := sub_eq_zero.mpr (radius_spec hα s (Ioo_subset_Icc_self hc)).2
  have hmem : ∀ᶠ z in 𝓝 (s,c), g z ∈ Icc (0:ℝ) 1 :=
    hg.continuousAt.eventually (by rw [h₀]; exact Icc_mem_nhds hr.1 hr.2)
  filter_upwards [hmem,hg'] with z hz hz'
  exact radius_unique hα hz (sub_eq_zero.mp (hz'.trans he))

theorem point_smooth (hα : 0 < α) (s : ℝ) (hc : c ∈ Ioo 0 (peak α)) :
    ContDiffAt ℝ 1 (Function.uncurry (point α)) (s,c) :=
  (ray_C1 α).contDiffAt.comp _ (contDiffAt_fst.prodMk (radius_smooth hα s hc))

end Lens
end
end SmalePugh.Proof
end

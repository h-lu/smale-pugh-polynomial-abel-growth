module

public import SmalePugh.Proof.ChartMixture
import Mathlib.Tactic.Linarith

/-!
# Three low coefficients and the relations surviving a singular limit
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Cub
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Polynomial

open Inverse

structure Admissible (y : Bundle) : Prop where
  valid : y.1.valid
  normalized : Normalized y.1.data
  one : gauge y.2 = 1
  meanB : y.1 8 = y.1.delta*y.2 0
  meanA : y.1 7 = y.1.delta*y.2 1
  cross : y.1 6*y.2 3 = y.1.beta*y.2 2
  constant : tay (mix y) 0 0 = ((-2*y.2 0 : ℝ) : ℂ)
  first : tay (mix y) 0 1 = ((4*y.1 8*y.2 0-2*y.2 1 : ℝ) : ℂ)
  second : tay (tailMix y) 0 2 = ((8*y.2 2/15 : ℝ) : ℂ)

theorem ray_jet (x : Chart) (hx : x.valid) (j : ℕ) :
    (jet x.data (j+2) 1 : ℂ) = (x.delta:ℂ)*tay (mix (x,ray x)) 0 j := by
  have he : I x.data =ᶠ[𝓝 0] fun z => (x.delta:ℂ) * mix (x,ray x) z :=
    ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (mix_spec x)).mono fun _ hz => hz hx
  rw [← tay_I,tay_congr he,tay_mul (mix_family _).slice]

theorem tail_jet (x : Chart) (hx : x.valid) :
    ((8*x 2*x 6/15:ℝ) : ℂ) = (x.delta:ℂ)*tay (tailMix (x,ray x)) 0 2 := by
  have he : I (shift x 0 0).data =ᶠ[𝓝 0] fun z => (x.delta:ℂ) * tailMix (x,ray x) z :=
    ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (tail_spec x)).mono fun _ hz => hz hx
  have h4 : jet (shift x 0 0).data 4 1 = 8*x 2*x 6/15 := chart_four (shift x 0 0) hx.1 rfl rfl
  rw [← h4,← tay_I (shift x 0 0).data 2,tay_congr he,
    tay_mul (tail_family _).slice]

theorem admissible_ray (x : Chart) (hx : x.valid) (hn : NormalizedNoncenter x.data) :
    Admissible (x,ray x) := by
  have h := (centers x hx).2.2 hn.2.2
  have hd := Complex.ofReal_ne_zero.mpr h.ne'
  refine ⟨hx,hn.2.1,gauge_ray _ hx h,?_,?_,?_,?_,?_,?_⟩
  · simp [ray,mul_div_cancel₀ _ h.ne']
  · simp [ray,mul_div_cancel₀ _ h.ne']
  · simp [ray]; ring
  · apply mul_left_cancel₀ hd
    rw [← ray_jet x hx 0,(chart_first x).1]
    simp [ray]
    field_simp
  · apply mul_left_cancel₀ hd
    rw [← ray_jet x hx 1,(chart_first x).2]
    simp [ray]
    field_simp
  · apply mul_left_cancel₀ hd
    rw [← tail_jet x hx]
    simp [ray]
    field_simp

theorem continuous_scale_data : Continuous (fun x : Chart => scale x.data) := by
  simp only [chart_data]
  exact (continuous_scale 3).comp smooth_columns.continuous

theorem admissible_closed : IsClosed {y : Bundle | Admissible y} := by
  have hd : Continuous Chart.delta := by unfold Chart.delta Chart.beta; fun_prop
  have hb := smooth_beta.continuous
  have hs := continuous_scale_data
  have hg : Continuous gauge := by unfold gauge; fun_prop
  have hm (i : ℕ) : Continuous (fun y => tay (mix y) 0 i) :=
    continuous_iff_continuousAt.mpr fun y => ((mix_family y).taylor i).continuousAt
  have ht : Continuous (fun y => tay (tailMix y) 0 2) :=
    continuous_iff_continuousAt.mpr fun y => ((tail_family y).taylor 2).continuousAt
  have he : {y : Bundle | Admissible y} =
      {y | y.1 0^2+y.1 1^2 = 1} ∩ {y | 0 ≤ y.1 2} ∩ {y | scale y.1.data = 1} ∩
      {y | gauge y.2 = 1} ∩ {y | y.1 8 = y.1.delta*y.2 0} ∩
      {y | y.1 7 = y.1.delta*y.2 1} ∩ {y | y.1 6*y.2 3 = y.1.beta*y.2 2} ∩
      {y | tay (mix y) 0 0 = ((-2*y.2 0 : ℝ) : ℂ)} ∩
      {y | tay (mix y) 0 1 = ((4*y.1 8*y.2 0-2*y.2 1 : ℝ) : ℂ)} ∩
      {y | tay (tailMix y) 0 2 = ((8*y.2 2/15 : ℝ) : ℂ)} := by
    ext y
    simp only [mem_ofPred,mem_inter_iff]
    constructor
    · rintro ⟨⟨ha,hb⟩,hc,hd,he,hf,hg,hh,hi,hj⟩
      exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,he⟩,hf⟩,hg⟩,hh⟩,hi⟩,hj⟩
    · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,he⟩,hf⟩,hg⟩,hh⟩,hi⟩,hj⟩
      exact ⟨⟨ha,hb⟩,hc,hd,he,hf,hg,hh,hi,hj⟩
  rw [he]
  repeat' apply IsClosed.inter
  all_goals first | apply isClosed_eq | apply isClosed_le
  all_goals first | exact hs.comp (continuous_fst (Y := Direction)) | fun_prop

end
end SmalePugh.Proof.Cub
end

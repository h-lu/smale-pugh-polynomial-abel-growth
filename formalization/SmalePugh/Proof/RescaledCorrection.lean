module

public import SmalePugh.Proof.RootStability
import Mathlib.Tactic.Linarith

/-!
# Subtraction of a known primitive on a shrinking segment
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Gaps
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Scalar Real Kinetics Polynomial

variable {α : Type} {l : Filter α} {c : ℝ} {δ h τ r W : α → ℝ}
  {D : α → Drive} {Y : α → ℝ → ℝ}

def rescaled (U : ℝ → ℝ) (c r W v : ℝ) := U (readAt c r v) / W^2

theorem shrinking {a b : ℝ} (hr : Tendsto r l (𝓝 0)) (hc : c ∈ Ioo (0:ℝ) 1) :
    ∀ᶠ i in l, MapsTo (readAt c (r i)) (Icc a b) unitSeg := by
  apply filter_uniform isCompact_Icc
  intro v _
  have hu : Tendsto (fun z : α × ℝ => readAt c (r z.1) z.2) (l ×ˢ 𝓝 v) (𝓝 c) := by
    simpa [readAt] using (((hr.comp tendsto_fst).mul tendsto_snd).const_add c)
  exact hu.eventually (Icc_mem_nhds hc.1 hc.2)

theorem read_deriv (c r v : ℝ) : HasDerivAt (readAt c r) r v := by
  simpa only [mul_one] using! (((hasDerivAt_id' v).const_mul r).const_add c)

theorem scaled_step {d : Drive} {w h₀ τ₀ : ℝ}
    {y f : ℝ → ℝ} {t f' : ℝ} (hw : 0 < w)
    (hy : Correction d h₀ τ₀ y)
    (hf : HasDerivAt f f' t) (ht : t ∈ unitSeg) :
    HasDerivWithinAt (fun t => d.U h₀ y t/w^2 - d.U h₀ f t/w^2)
      (2*h₀/w^2*(d.A.eval t-f') +
        2*h₀/w*d.B.eval t * floorRoot (τ₀/w) (d.U h₀ y t/w^2)) unitSeg t := by
  have he (t : ℝ) : d.U h₀ y t/w^2 - d.U h₀ f t/w^2 = 2*h₀/w^2*(y t-f t) := by
    unfold Drive.U
    ring
  simp_rw [he]
  convert ((hy t ht).sub hf.hasDerivWithinAt).const_mul (2*h₀/w^2) using 1
  rw [← floor_div hw]
  unfold Drive.rhs Drive.U
  field_simp
  ring

theorem moving_of_correction (hc : c ∈ Ioo (0:ℝ) 1) (hr : Tendsto r l (𝓝 0))
    (hw : ∀ᶠ i in l, 0 < W i) (ht : Tendsto (fun i => τ i/W i) l (𝓝 0))
    (hy : ∀ᶠ i in l, Correction (D i) (h i) (τ i) (Y i))
    {f f' : α → ℝ → ℝ} (hi : ∀ᶠ i in l, f i c = Y i c)
    (hf : ∀ i t, HasDerivAt (f i) (f' i t) t)
    {u u' : α → ℝ → ℝ} (hu : ∀ i, u i 0 = 0) (hd : ∀ i t, HasDerivAt (u i) (u' i t) t) :
    Moving l (fun i => τ i/W i)
      (fun i => rescaled ((D i).U (h i) (Y i)) c (r i) (W i))
      (fun i v => rescaled ((D i).U (h i) (f i)) c (r i) (W i) v + u i v)
      (fun i v => r i*(2*h i/W i^2)*((D i).A.eval (readAt c (r i) v) -
        f' i (readAt c (r i) v)) - u' i v)
      (fun i v => r i*(2*h i/W i)*(D i).B.eval (readAt c (r i) v)) := by
  refine ⟨ht,?_,fun a b => ?_⟩
  · filter_upwards [hi] with i hi'
    simp only [rescaled,Drive.U,readAt,hu,hi',mul_zero,add_zero]
  filter_upwards [hw,hy,shrinking (a := a) (b := b) hr hc] with i hw' hy' hm v hv
  have hs := scaled_step hw' hy' (hf i _) (hm hv)
  have he := (hs.scomp v (read_deriv c (r i) v).hasDerivWithinAt hm).sub
    (hd i v).hasDerivWithinAt
  simp only [Pi.sub_def,Function.comp_def,smul_eq_mul] at he
  simp only [sub_add_eq_sub_sub,rescaled]
  convert he using 1
  ring

end
end SmalePugh.Proof.Gaps
end

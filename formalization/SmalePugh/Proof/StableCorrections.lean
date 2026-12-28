module

public import SmalePugh.Proof.DriveVariation
import Mathlib.Tactic.Linarith

/-!
# Uniform limits of anchored corrections and removal of the large state cutoff
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Gaps
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Real Polynomial Scalar Kinetics

variable {α : Type} {l : Filter α} {c t : ℝ} {x v : ℝ → ℝ}
  {X V : α → ℝ → ℝ} {δ h τ : α → ℝ} {D : α → Drive}

theorem integrated (hc : c ∈ unitSeg) (hx : Derives x v unitSeg)
    (hd : ∀ᶠ i in l, Derives (X i) (V i) unitSeg)
    (hi : Tendsto (fun i => X i c) l (𝓝 (x c)))
    (he : ∀ t ∈ unitSeg, Tendsto (fun z : α × ℝ => V z.1 z.2 - v z.2)
      (l ×ˢ 𝓝 t) (𝓝 0)) : TendstoUniformlyOn X x l unitSeg := by
  have hi' := hi.sub_const (x c)
  rw [sub_self] at hi'
  have hd' := hd.mono fun _ h => h.delta hx
  have hε (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ i in l, ∀ t ∈ unitSeg, |V i t - v t| ≤ 0 * |X i t - x t| + ε := by
    simp only [zero_mul,zero_add]
    apply filter_uniform isCompact_Icc
    intro t ht
    exact (he t ht).abs.eventually (ge_mem_nhds (by simpa))
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε h
  filter_upwards [small_segment hc hd' hi' hε ε h] with i hh u hu
  rw [dist_comm,Real.dist_eq]
  exact hh u hu

theorem uniform_along {β : Type} {m : Filter β} {i : β → α} {z : β → ℝ}
    {S : Set ℝ} (hX : TendstoUniformlyOn X x l S) (hx : ContinuousOn x S)
    (hi : Tendsto i m l) (hz : Tendsto z m (𝓝 t)) (ht : t ∈ S) (hm : ∀ᶠ j in m, z j ∈ S) :
    Tendsto (fun j => X (i j) (z j)) m (𝓝 (x t)) := by
  have hh := (hx t ht).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hz,hm⟩)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [hi.eventually (Metric.tendstoUniformlyOn_iff.mp hX _ (half_pos he)),hm,
    Metric.tendsto_nhds.mp hh _ (half_pos he)] with j hj hm' he'
  refine (dist_triangle _ (x (z j)) _).trans_lt ?_
  rw [dist_comm _ (x (z j))]
  exact (add_lt_add (hj _ hm') he').trans_eq (add_halves ε)

theorem unclipped (hδ : Tendsto δ l (𝓝[>] 0))
    (hx : TendstoUniformlyOn X x l unitSeg) (hc : ContinuousOn x unitSeg) :
    ∀ᶠ i in l, ∀ t ∈ unitSeg, |X i t| ≤ (δ i)⁻¹ := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hx _ one_pos,
    (tendsto_inv_nhdsGT_zero.comp hδ).eventually (eventually_ge_atTop (1+M))] with i hi hd t ht
  refine (norm_le_norm_sub_add (X i t) (x t) (E := ℝ) |>.trans ?_)
  have hh := hi _ ht
  rw [dist_comm,dist_eq_norm] at hh
  exact (add_le_add hh.le (hM _ ht)).trans hd

theorem clipped_small (hδ : Tendsto δ l (𝓝[>] 0)) (hh : Tendsto (fun i => h i/δ i) l (𝓝 0))
    (Y : α → ℝ) (T : α → ℝ) :
    Tendsto (fun i => 2*h i * clip (fun _ => 0) (δ i)⁻¹ (T i) (Y i)) l (𝓝 0) := by
  have ha := hh.abs.const_mul 2
  rw [abs_zero,mul_zero] at ha
  apply squeeze_zero_norm' _ ha
  filter_upwards [hδ.eventually self_mem_nhdsWithin] with i hi
  have h₀ : 0 < δ i := hi
  have hv := clip_mem (inv_nonneg.mpr h₀.le) (fun _ => 0) (T i) (Y i)
  rw [Metric.mem_closedBall,dist_zero_right] at hv
  rw [norm_mul,norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
    Real.norm_eq_abs,abs_div,abs_of_pos h₀,div_eq_mul_inv,← mul_assoc]
  exact mul_le_mul_of_nonneg_left hv (by positivity)

def Correction (d : Drive) (h τ : ℝ) (y : ℝ → ℝ) : Prop :=
  Derives y (fun t => d.rhs h τ t (y t)) unitSeg

theorem take_correction (hδ : Tendsto δ l (𝓝[>] 0))
    (hx : TendstoUniformlyOn X x l unitSeg) (hc : ContinuousOn x unitSeg)
    (hd : ∀ᶠ i in l, Derives (X i) (fun t => (D i).field (δ i) (h i) (τ i) t (X i t))
      unitSeg) : ∀ᶠ i in l, Correction (D i) (h i) (τ i) (X i) := by
  filter_upwards [unclipped hδ hx hc,hd] with i hi hi' t ht
  have he : dist (X i t) ((fun _ => (0:ℝ)) t) ≤ (δ i)⁻¹ := by
    rw [dist_zero_right,Real.norm_eq_abs]
    exact hi _ ht
  have hh := hi' _ ht
  simp only [Drive.field,clamp_eq (x := fun _ => 0) (t := t) he] at hh
  exact hh

end
end SmalePugh.Proof.Gaps
end

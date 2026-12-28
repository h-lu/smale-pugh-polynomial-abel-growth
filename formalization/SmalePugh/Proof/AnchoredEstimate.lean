module

public import SmalePugh.Proof.Tracking
public import SmalePugh.Proof.Stretch
import Mathlib.Tactic.Linarith

/-!
# Two-sided stability from a marked time on an interval
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Gaps
open SmalePugh.Support
@[expose] public section


open Scalar Real
open scoped NNReal

variable {a b c t ε K : ℝ} {x x' : ℝ → ℝ} {α : Type} {l : Filter α}

def Derives (x x' : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, HasDerivWithinAt x (x' t) I t

theorem Derives.cont {I : Set ℝ} (h : Derives x x' I) : ContinuousOn x I :=
  fun _ ht => (h _ ht).continuousWithinAt

theorem Derives.restrict {I J : Set ℝ} (h : Derives x x' I) (hs : J ⊆ I) :
    Derives x x' J := fun _ ht => (h _ (hs ht)).mono hs

theorem Derives.delta {I : Set ℝ} {y y' : ℝ → ℝ} (h : Derives x x' I) (hy : Derives y y' I) :
    Derives (fun t => x t - y t) (fun t => x' t - y' t) I :=
  fun _ ht => (h _ ht).sub (hy _ ht)

theorem Derives.anchored (h : Derives x x' (Icc a b)) (hc : c ∈ Icc a b)
    (ht : t ∈ Icc a b)
    (hb : ∀ z ∈ Icc a b, |x' z| ≤ K*|x z| + ε) :
    |x t| ≤ gronwallBound |x c| ((b-a)*K) ((b-a)*ε) 1 := by
  let g := x ∘ stretch c t
  let g' := fun s => (t-c) * x' (stretch c t s)
  have hm : MapsTo (stretch c t) (Icc (0:ℝ) 1) (Icc a b) :=
    fun _ hs => uIcc_subset_Icc hc ht (stretch_mem c t hs)
  have hd : Derives g g' (Icc 0 1) := fun s hs =>
    (h _ (hm hs)).scomp s (stretch_deriv c t s).hasDerivWithinAt hm
  have hd' (s) (hs : s ∈ Ico (0:ℝ) 1) : HasDerivWithinAt g (g' s) (Ici s) s :=
    (hd _ (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE hs.2) (Icc_subset_Icc_left hs.1))
  have he' (s) (hs : s ∈ Ico (0:ℝ) 1) : ‖g' s‖ ≤ (b-a)*K*‖g s‖ + (b-a)*ε := by
    simp only [Real.norm_eq_abs,g',abs_mul,g,Function.comp_apply]
    rw [mul_assoc (b-a),← mul_add]
    exact mul_le_mul (abs_le.mpr (by constructor <;> linarith [hc.1,hc.2,ht.1,ht.2]))
      (hb _ (hm (Ico_subset_Icc_self hs))) (abs_nonneg _) (sub_nonneg.mpr (hc.1.trans hc.2))
  simpa only [g,Function.comp_apply,stretch_one,stretch_zero,Real.norm_eq_abs,sub_zero] using
    norm_le_gronwallBound_of_norm_deriv_right_le hd.cont hd' le_rfl he' 1
      (right_mem_Icc.mpr zero_le_one)

theorem small_segment {X V : α → ℝ → ℝ} (hc : c ∈ Icc a b)
    (hd : ∀ᶠ i in l, Derives (X i) (V i) (Icc a b))
    (hi : Tendsto (fun i => X i c) l (𝓝 0))
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ t ∈ Icc a b, |V i t| ≤ K*|X i t| + ε)
    (ε : ℝ) (hε : 0 < ε) : ∀ᶠ i in l, ∀ t ∈ Icc a b, |X i t| < ε := by
  have hu : Continuous (fun z : ℝ × ℝ => gronwallBound |z.1| ((b-a)*K) ((b-a)*z.2) 1) := by
    unfold gronwallBound
    split_ifs <;> fun_prop
  have hv := (hu.tendsto (0,0)).eventually (gt_mem_nhds (show
    gronwallBound |(0:ℝ)| ((b-a)*K) ((b-a)*0) 1 < ε by simp [gronwallBound_ε0_δ0,hε]))
  rw [nhds_prod_eq] at hv
  obtain ⟨s,hs,v,hv,hh⟩ := eventually_prod_iff.mp hv
  obtain ⟨η,hη,hη'⟩ := ((hv.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and
    self_mem_nhdsWithin).exists
  filter_upwards [hd,hi.eventually hs,he η hη'] with i hd' hi' he' t ht
  exact (hd'.anchored hc ht he').trans_lt (hh hi' hη)

end
end SmalePugh.Proof.Gaps
end

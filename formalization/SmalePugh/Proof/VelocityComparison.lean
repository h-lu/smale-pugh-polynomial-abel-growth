module

public import SmalePugh.Proof.SmallDefect
import Mathlib.Tactic.Linarith

/-!
# Contraction for decreasing fields with a moving time interval
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Kinetics
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Real Scalar

def Trace (F : RHS) (a b : ℝ) (x : ℝ → ℝ) := Follows F a b (x a) x

variable {F G : RHS} {a b : ℝ} {x y B B' : ℝ → ℝ}

theorem trace_upper (hx : Trace F a b x) (hy : Trace G a b y)
    (hB : ∀ t, HasDerivAt B (B' t) t ∧ 0 ≤ B t)
    (he : ∀ t ∈ Icc a b, y t ≤ x t → F t (x t) - G t (y t) < B' t)
    {t : ℝ} (ht : t ∈ Icc a b) : x t-y t ≤ |x a-y a| + B t := by
  have hab := ht.1.trans ht.2
  have h : ContinuousOn (fun s => x s - y s) (Icc a b) :=
    (on_segment hab hx).1.sub (on_segment hab hy).1
  exact image_le_of_deriv_right_lt_deriv_boundary h (f' := fun s => F s (x s) - G s (y s))
    (fun s hs => (from_right hx hs).sub (from_right hy hs))
    (B := fun s => |x a - y a| + B s) (B' := B')
    ((le_abs_self _).trans (le_add_of_nonneg_right (hB a).2))
    (fun s => (hB s).1.const_add _) (fun s hs hh => he s (Ico_subset_Icc_self hs)
      (sub_nonneg.mp (hh.symm ▸ add_nonneg (abs_nonneg _) (hB s).2))) ht

theorem trace_comparison {S : Set ℝ} (hx : Trace F a b x) (hy : Trace G a b y)
    (hB : ∀ t, HasDerivAt B (B' t) t ∧ 0 ≤ B t)
    (he : ∀ t ∈ Icc a b, ∀ u ∈ S, |F t u - G t u| < B' t)
    (hm : ∀ t ∈ Icc a b, (y t ∈ S ∧ Antitone (F t)) ∨ (x t ∈ S ∧ Antitone (G t)))
    {t : ℝ} (ht : t ∈ Icc a b) : |x t-y t| ≤ |x a-y a| + B t := by
  have hu : x t-y t ≤ |x a-y a| + B t := by
    apply trace_upper hx hy hB _ ht
    intro s hs hl
    rcases hm s hs with ⟨hy',hf⟩|⟨hx',hg⟩
    · linarith [hf hl,(abs_lt.mp (he s hs _ hy')).2]
    linarith [hg hl,(abs_lt.mp (he s hs _ hx')).2]
  have hv : y t-x t ≤ |y a-x a| + B t := by
    apply trace_upper hy hx hB _ ht
    intro s hs hl
    rcases hm s hs with ⟨hy',hf⟩|⟨hx',hg⟩
    · linarith [hf hl,(abs_lt.mp (he s hs _ hy')).1]
    linarith [hg hl,(abs_lt.mp (he s hs _ hx')).1]
  rw [abs_sub_comm] at hv
  exact abs_le.mpr ⟨by linarith,hu⟩

variable {ι : Type} {l : Filter ι} {a b : ι → ℝ} {X Y : ι → ℝ → ℝ}
  {U V : ι → RHS} {S : Set ℝ} {z w : ℝ}

theorem track (hh : SmallDefect l a b S (fun i t x => U i t x - V i t x))
    (hs : ∀ᶠ i in l, Trace (U i) (a i) (b i) (X i) ∧ Trace (V i) (a i) (b i) (Y i) ∧
      ∀ t ∈ Icc (a i) (b i), (Y i t ∈ S ∧ Antitone (U i t)) ∨ (X i t ∈ S ∧ Antitone (V i t)))
    (hX : Tendsto (fun i => X i (a i)) l (𝓝 z)) (hY : Tendsto (fun i => Y i (a i)) l (𝓝 z))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ t ∈ Icc (a i) (b i), |X i t - Y i t| ≤ ε := by
  have h₀ := (hX.sub hY).abs
  rw [sub_self,abs_zero] at h₀
  filter_upwards [hh _ (half_pos hε),hs,h₀.eventually (gt_mem_nhds (half_pos hε))] with
    i hi ⟨hu,hv,hm⟩ he t ht
  obtain ⟨B,B',hB,hg⟩ := hi
  exact (trace_comparison hu hv (fun s => ⟨(hB s).1,(hB s).2.1⟩) hg hm ht).trans
    ((add_le_add he.le (hB _).2.2).trans (by linarith))

theorem tracking_limit (hab : ∀ᶠ i in l, a i ≤ b i)
    (ht : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ t ∈ Icc (a i) (b i), |X i t - Y i t| ≤ ε)
    (hY : Tendsto (fun i => Y i (b i)) l (𝓝 w)) : Tendsto (fun i => X i (b i)) l (𝓝 w) := by
  have hh : Tendsto (fun i => X i (b i)-Y i (b i)) l (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [ht _ (half_pos hε),hab] with i hi h
    rw [Real.dist_eq,sub_zero]
    exact (hi _ (right_mem_Icc.mpr h)).trans_lt (half_lt_self hε)
  simpa only [sub_add_cancel,zero_add] using hh.add hY

end
end SmalePugh.Proof.Kinetics
end

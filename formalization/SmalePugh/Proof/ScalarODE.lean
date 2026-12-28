module

public import SmalePugh.Proof.Plane
import Mathlib.Tactic.Linarith

/-!
# Scalar equations on compact time intervals

A bounded Lipschitz extension is used to obtain full segments by
Picard–Lindelöf. Grönwall controls the dependence on both the initial
value and a constant shift of the vector field.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal
namespace SmalePugh.Proof.Scalar
open Support
@[expose] public section

abbrev RHS := ℝ → ℝ → ℝ

def shift (F : RHS) (δ : ℝ) : RHS := fun t y => F t y + δ
@[simp] theorem shift_zero (F : RHS) : shift F 0 = F := by ext; simp [shift]

structure Regular (F : RHS) (a b : ℝ) (K : ℝ≥0) : Prop where
  lip : ∀ t ∈ Icc a b, LipschitzWith K (F t)
  cont : ∀ y, ContinuousOn (fun t => F t y) (Icc a b)
  bound : ∃ M : ℝ≥0, ∀ t ∈ Icc a b, ∀ y, ‖F t y‖ ≤ M

variable {F G : RHS} {x y : ℝ → ℝ} {a b r s δ γ ε : ℝ} {K : ℝ≥0}

theorem Regular.shifted (h : Regular F a b K) (δ : ℝ) : Regular (shift F δ) a b K := by
  obtain ⟨M,hM⟩ := h.bound
  refine ⟨fun t ht => ?_,fun y => (h.cont y).add continuousOn_const,
    M+‖δ‖₊,fun t ht y => ?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [shift,shift,dist_add_right]
    exact (h.lip t ht).dist_le_mul _ _
  · exact (norm_add_le _ _).trans (add_le_add_left (hM _ ht _) _)

theorem Regular.solution (h : Regular F a b K) (hab : a ≤ b) (r : ℝ) :
    ∃ x, Follows F a b r x := by
  obtain ⟨M,hM⟩ := h.bound
  have hpl : IsPicardLindelof F (⟨a,left_mem_Icc.mpr hab⟩ : Icc a b) r
      (M * (b-a).toNNReal) 0 M K := by
    refine ⟨fun t ht => (h.lip t ht).lipschitzOnWith, fun z _ => h.cont z,
      fun t ht y _ => hM _ ht y,?_⟩
    simp [max_eq_left (sub_nonneg.mpr hab),Real.coe_toNNReal _ (sub_nonneg.mpr hab)]
  obtain ⟨x,hi,hd⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  unfold Follows
  rw [uIcc_of_le hab]
  exact ⟨x,hi,fun t ht => (hd t ht).continuousWithinAt,hd⟩

theorem on_segment (hab : a ≤ b) (hx : Follows F a b r x) :
    ContinuousOn x (Icc a b) ∧ ∀ t ∈ Icc a b, HasDerivWithinAt x (F t (x t)) (Icc a b) t := by
  rw [← uIcc_of_le hab]
  exact hx.2

theorem from_right (hx : Follows F a b r x) {t : ℝ} (ht : t ∈ Ico a b) :
    HasDerivWithinAt x (F t (x t)) (Ici t) t :=
  ((on_segment (ht.1.trans ht.2.le) hx).2 _ (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
    (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1))

theorem compare (h : ∀ t ∈ Icc a b, LipschitzWith K (F t))
    (hx : Follows F a b r x) (hy : Follows G a b s y)
    (he : ∀ t ∈ Icc a b, dist (G t (y t)) (F t (y t)) ≤ ε)
    (t : ℝ) (ht : t ∈ Icc a b) :
    dist (x t) (y t) ≤ gronwallBound (dist r s) K ε (t-a) := by
  have hab := ht.1.trans ht.2
  have hb := dist_le_of_approx_trajectories_ODE_of_mem
    (s := fun _ => univ) (v := F) (εf := 0) (εg := ε)
    (fun t ht => (h t (Ico_subset_Icc_self ht)).lipschitzOnWith)
    (on_segment hab hx).1 (fun _ ht => from_right hx ht) (fun _ _ => (dist_self _).le)
    (fun _ _ => trivial) (on_segment hab hy).1 (fun _ ht => from_right hy ht)
    (fun t ht => he t (Ico_subset_Icc_self ht)) (fun _ _ => trivial)
    (show dist (x a) (y a) ≤ dist r s by rw [hx.1,hy.1]) t ht
  simpa only [zero_add] using hb

theorem shift_bound (h : Regular F a b K) (hx : Follows (shift F δ) a b r x)
    (hy : Follows (shift F γ) a b s y) (t : ℝ) (ht : t ∈ Icc a b) :
    dist (x t) (y t) ≤ gronwallBound (dist r s) K (dist δ γ) (b-a) := by
  have h₀ : ∀ t ∈ Icc a b, dist (shift F γ t (y t)) (shift F δ t (y t)) ≤ dist δ γ := by
    intro u _
    rw [shift,shift,dist_add_left,dist_comm]
  exact (compare (h.shifted δ).lip hx hy h₀ t ht).trans
    (gronwallBound_mono dist_nonneg dist_nonneg K.coe_nonneg (sub_le_sub_right ht.2 a))

theorem small_error (K : ℝ≥0) (T r δ : ℝ) (hε : 0 < ε) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 (r,δ), gronwallBound (dist z.1 r) K (dist z.2 δ) T < ε := by
  have hc : Continuous (fun z : ℝ × ℝ => gronwallBound (dist z.1 r) K (dist z.2 δ) T) := by
    unfold gronwallBound
    split_ifs <;> fun_prop
  exact (hc.tendsto (r,δ)).eventually (gt_mem_nhds (show gronwallBound (dist r r) K (dist δ δ) T < ε by simpa only [dist_self,gronwallBound_ε0_δ0]))

theorem Regular.family (h : Regular F a b K) (hab : a ≤ b) :
    ∃ X : ℝ × ℝ → ℝ → ℝ, (∀ z, Follows (shift F z.2) a b z.1 (X z)) ∧
      ∀ t ∈ Icc a b, Continuous (fun z => X z t) := by
  choose X hX using fun z : ℝ × ℝ => (h.shifted z.2).solution hab z.1
  refine ⟨X,hX,fun t ht => continuous_iff_continuousAt.mpr ?_⟩
  intro z
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [small_error K (b-a) z.1 z.2 hε] with w hw
  exact (shift_bound h (hX w) (hX z) t ht).trans_lt hw

/-- Strict comparison uses only the behavior when the two curves meet,
including the endpoint where a one-sided derivative is sufficient. -/
theorem forced_lt (hab : a < b) (hd : δ < γ) (hx : Follows (shift F δ) a b r x)
    (hy : Follows (shift F γ) a b r y) : x b < y b := by
  let f := fun t => x t - y t
  let f' := fun t => shift F δ t (x t) - shift F γ t (y t)
  have hf : ContinuousOn f (Icc a b) := (on_segment hab.le hx).1.sub (on_segment hab.le hy).1
  have hf' (t) (ht : t ∈ Ico a b) : HasDerivWithinAt f (f' t) (Ici t) t :=
    (from_right hx ht).sub (from_right hy ht)
  have hneg (t) (he : f t = 0) : f' t < 0 := by
    have he' : x t = y t := sub_eq_zero.mp he
    exact sub_neg.mpr (by rw [shift,shift,he']; exact add_lt_add_right hd _)
  have hle {t : ℝ} (ht : t ∈ Icc a b) : f t ≤ 0 :=
    image_le_of_deriv_right_lt_deriv_boundary hf hf'
      (show f a ≤ (fun _ => (0:ℝ)) a by simp [f,hx.1,hy.1]) (fun t => hasDerivAt_const t 0)
      (fun t _ => hneg t) ht
  apply sub_neg.mp
  refine lt_of_le_of_ne (hle (right_mem_Icc.mpr hab.le)) ?_
  intro he
  have hdb : HasDerivWithinAt f (f' b) (Icc a b) b :=
    ((on_segment hab.le hx).2 _ (right_mem_Icc.mpr hab.le)).sub
      ((on_segment hab.le hy).2 _ (right_mem_Icc.mpr hab.le))
  have hd' := hasDerivWithinAt_iff_tendsto_slope.mp
    (hdb.mono (show Ico a b ⊆ Icc a b from Ico_subset_Icc_self))
  rw [sdiff_singleton_eq_self (right_notMem_Ico)] at hd'
  have hmem : Ico a b ∈ 𝓝[<] b := Ico_mem_nhdsLT hab
  have eq : 𝓝[Ico a b] b = 𝓝[<] b :=
    nhdsWithin_Ico_eq_nhdsLT hab
  rw [eq] at hd'
  obtain ⟨t,ht,hlt⟩ := ((eventually_mem_set.mpr hmem).and
    (hd'.eventually (gt_mem_nhds (hneg b he)))).exists
  change slope f b t < 0 at hlt
  rw [slope_def_field,show f b = 0 from he,sub_zero] at hlt
  exact hlt.not_ge (div_nonneg_of_nonpos (hle (Ico_subset_Icc_self ht)) (sub_nonpos.mpr ht.2.le))

end
end SmalePugh.Proof.Scalar
end

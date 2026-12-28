module

public import SmalePugh.Proof.Volterra

/-!
# Analytic path charts for local right sides
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff unitInterval
namespace SmalePugh.Proof.Curve
open Support
@[expose] public section

variable {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  {x : Curve E}

theorem local_derivative {F : Curve E → Curve E} (h : DifferentiableAt ℝ F x)
    (hf : ∀ (u v : Curve E) (t : I), u t = v t → F u t = F v t)
    (u v : Curve E) (t : I) (he : u t = v t) :
    fderiv ℝ F x u t = fderiv ℝ F x v t := by
  have hd (w : Curve E) :
      HasDerivAt (fun s : ℝ => F (x + s • w) t) (fderiv ℝ F x w t) 0 := by
    have hw : HasDerivAt (fun s : ℝ => x + s • w) w 0 := by
      simpa using (((hasDerivAt_id' (0:ℝ)).smul_const w).const_add x)
    have h' : HasFDerivAt F (fderiv ℝ F x) (x+(0:ℝ) • w) := by
      simpa using h.hasFDerivAt
    exact (ContinuousMap.evalCLM ℝ t).hasFDerivAt.comp_hasDerivAt _ (h'.comp_hasDerivAt 0 hw)
  apply (hd u).unique
  apply (hd v).congr_of_eventuallyEq
  exact Eventually.of_forall fun s => hf _ _ _ (by simp [he])

variable [CompleteSpace E] [CompleteSpace P]

theorem solve {F : P × Curve E → Curve E} {r : P → E} {p : P}
    (hF : AnalyticAt ℝ F (p,x)) (hr : AnalyticAt ℝ r p)
    (hl : ∀ (u v : Curve E) (t : I), u t = v t → F (p,u) t = F (p,v) t)
    (hx : x = const (r p) + J (F (p,x))) :
    ∃ u : P → Curve E, AnalyticAt ℝ u p ∧ u p = x ∧
      ∀ᶠ q in 𝓝 p, u q = const (r q) + J (F (q,u q)) := by
  let G (z : P × Curve E) := z.2 - J (F z) - const (r z.1)
  have hG : AnalyticAt ℝ G (p,x) := by
    exact (analyticAt_snd.sub ((J.analyticAt _).comp hF)).sub
      ((const.analyticAt _).comp (hr.comp analyticAt_fst))
  have hi : Function.Bijective (fderiv ℝ (fun z => G (p,z)) x) := by
    have df : DifferentiableAt ℝ (fun z => F (p,z)) x :=
      hF.differentiableAt.comp x (hasFDerivAt_prodMk_right p x).differentiableAt
    have d := ((hasFDerivAt_id (𝕜 := ℝ) x).sub
      (J.hasFDerivAt.comp x df.hasFDerivAt)).sub_const (const (r p))
    have he : fderiv ℝ (fun z => G (p,z)) x = _ := d.fderiv
    rw [he]
    exact volterra (local_derivative df hl)
  have h0 : G (p,x) = 0 := sub_eq_zero.mpr (sub_eq_iff_eq_add.mpr hx)
  obtain ⟨u,hu,he,hq⟩ := implicit_section (n := ω) hG.contDiffAt (by simp) hi
  refine ⟨u,hu.analyticAt,he,?_⟩
  filter_upwards [hq] with q h
  exact sub_eq_iff_eq_add.mp (sub_eq_zero.mp (h.trans h0))

omit [CompleteSpace E] in
theorem unit_follows_iff {F : ℝ → E → E} {u : E} {y : ℝ → E} :
    Follows F 0 1 u y ↔ y 0 = u ∧ ∀ t ∈ I, HasDerivWithinAt y (F t (y t)) I t := by
  unfold Follows
  rw [uIcc_of_le (zero_le_one (α := ℝ))]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,fun t ht => (h.2 t ht).continuousWithinAt,h.2⟩⟩

theorem out_solution {F : ℝ → E → E} {g : Curve E} {r : E}
    (h : x = const r + J g) (hg : ∀ t : I, g t = F t (x t)) : Follows F 0 1 r (out x) := by
  rw [unit_follows_iff]
  have he (t : ℝ) (ht : t ∈ I) : out x t = r + ∫ s in (0:ℝ)..t, out g s := by
    rw [out_mem _ ht,h]
    rfl
  refine ⟨by rw [he _ (left_mem_Icc.mpr zero_le_one),intervalIntegral.integral_same,add_zero],
    fun t ht => ?_⟩
  have hd := ((primitive g t).const_add r).hasDerivWithinAt (s := I)
  rw [out_mem _ ht,hg] at hd
  rw [out_mem _ ht]
  exact hd.congr he (he _ ht)

theorem eq_integral {y : ℝ → E} {F : ℝ → E → E} {r : E}
    (h : Follows F 0 1 r y) {g : Curve E}
    (hg : ∀ t : I, g t = F t (y t)) (hy : ∀ t : I, x t = y t) :
    x = const r + J g := by
  rw [unit_follows_iff] at h
  ext t
  rw [hy,ContinuousMap.add_apply,const_apply,J_apply,← h.1,add_comm]
  apply Eq.symm
  rw [← eq_sub_iff_add_eq]
  refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le t.2.1 ?_ ?_
    ((continuous_out g).intervalIntegrable _ _)
  · exact (show ContinuousOn y I from fun s hs => (h.2 _ hs).continuousWithinAt).mono
      (Icc_subset_Icc_right t.2.2)
  · intro s hs
    have hs' : s ∈ Ioo (0:ℝ) 1 := ⟨hs.1,hs.2.trans_le t.2.2⟩
    have hm : s ∈ I := Ioo_subset_Icc_self hs'
    rw [out_mem _ hm,hg]
    exact ((h.2 s hm).hasDerivAt (Icc_mem_nhds hs'.1 hs'.2)).hasDerivWithinAt

end
end SmalePugh.Proof.Curve
end

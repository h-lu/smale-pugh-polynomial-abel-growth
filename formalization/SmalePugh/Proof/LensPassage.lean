module

public import SmalePugh.Proof.LensSection

/-!
# First passage of the original polynomial lens field
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Lens.Frame
open Support Support.Lens Support.Flow Support.Planar
@[expose] public section

variable (A : Frame) {σ e b s r c κ : ℝ} {y : ℝ → ℝ} {f g : BiPoly}

theorem transversality (he : 0 < e) (hs : s = 0 ∨ s = 3)
    (hv : A.safe s c (e/c)) :
    (lens A.c A.pos A.α A.M e (point A.α s c)).1 ≠ 0 := by
  let x := point A.α s c
  have h := point_lower A.positive hs hv.1
  have ht : x.1 = 1/2 := h.1
  have hκ : e/c * level A.α x = e := by
    rw [show level A.α x = c from (radius_spec A.positive s (Ioo_subset_Icc_self hv.1)).2]
    exact div_mul_cancel₀ _ hv.1.1.ne'
  have hr := (A.ratio_spec s (Ioo_subset_Ico_self hv.1)).2
  have hp : 0 < angular A.α x (A.divided e (e/c) x) := by
    rw [A.divided_angular hr hκ]
    exact mul_pos (point_inside A.positive s hv.1).kpos hv.2.2
  rw [A.divided_eq hκ he hv.2.1,angular,Prod.smul_fst,ht,sub_self,zero_mul,sub_zero] at hp
  intro hzero
  change (lens A.c A.pos A.α A.M e x).1 = 0 at hzero
  simp [hzero] at hp

theorem clock_cont {c : ℝ} (h : A.safe s c κ) :
    ContinuousAt (fun z : ℝ × ℝ × ℝ => A.duration z.1 z.2.1 z.2.2 *
      A.invV (point A.α z.1 z.2.1) z.2.2) (s,c,κ) := by
  obtain ⟨hc,hκ,hD⟩ := h
  have hi := point_inside A.positive s hc
  let P := fun z : ℝ × ℝ × ℝ => (z.1,z.2.1)
  have hp : ContinuousAt P (s,c,κ) := by unfold P; fun_prop
  have hx := (point_smooth A.positive s hc).continuousAt.comp (x := (s,c,κ)) (f := P) hp
  have hr := (radius_smooth A.positive s hc).continuousAt.comp (x := (s,c,κ)) (f := P) hp
  have hk := k_cont.continuousAt.comp hx.fst
  have hq : ContinuousAt (fun z : ℝ × ℝ × ℝ => A.ratio z.1 z.2.1) (s,c,κ) :=
    hx.snd.div hk hi.kpos.ne'
  let Z := fun z : ℝ × ℝ × ℝ => (point A.α z.1 z.2.1,A.ratio z.1 z.2.1,z.2.2)
  have hZ : ContinuousAt Z (s,c,κ) :=
    hx.prodMk (hq.prodMk (continuousAt_snd.comp continuousAt_snd))
  have hd := (A.aux_cont _ _ hκ).2.comp (x := (s,c,κ)) (f := Z) hZ
  have hv := (A.invV_cont _ hκ).comp (x := (s,c,κ))
    (f := fun z : ℝ × ℝ × ℝ => (point A.α z.1 z.2.1,z.2.2))
    (hx.prodMk (continuousAt_snd.comp continuousAt_snd))
  have hw : ContinuousAt (fun z : ℝ × ℝ × ℝ => sweep A.α z.1) (s,c,κ) :=
    (sweep_cont A.α).continuousAt.comp continuousAt_fst
  exact (((hr.pow 2).mul hw).div (hk.mul hd) (mul_pos hi.kpos hD).ne').mul hv

theorem rate_cont (hy : ContinuousOn y (Icc 0 3))
    (hs : ∀ t ∈ Icc (0:ℝ) 3, A.valid b e t (y t)) :
    ContinuousOn (A.rate b e y) (Icc 0 3) := by
  intro t ht
  let P := fun t => (t,b+e*y t,e/(b+e*y t))
  have hc : ContinuousWithinAt (fun t => b+e*y t) (Icc 0 3) t :=
    continuousWithinAt_const.add (continuousWithinAt_const.mul (hy _ ht))
  have hp : ContinuousWithinAt P (Icc 0 3) t :=
    continuousWithinAt_id.prodMk (hc.prodMk (continuousWithinAt_const.div hc (hs t ht).1.1.ne'))
  exact (A.clock_cont (hs t ht)).comp_continuousWithinAt (x := t) (f := P) hp

theorem rate_factor (he : 0 < e) (h : A.valid b e s (y s))
    (ho : 0 < σ*(1-e/(b+e*y s)*A.M)) :
    ∃ a : ℝ, 0 < a ∧ σ*A.rate b e y s = a*sweep A.α s := by
  let c := b+e*y s
  have hx := point_inside A.positive s h.1
  have hv := A.invV_pos hx (div_pos he h.1.1) ho
  refine ⟨σ*A.invV (A.position b e y s) (e/c)*radius A.α s c^2 /
    (k (A.position b e y s).1 * A.den s c (e/c)),
    div_pos (mul_pos hv (pow_pos (radius_mem A.positive s h.1).1 2))
      (mul_pos hx.kpos h.2.2),?_⟩
  unfold rate duration position c
  ring

theorem passage (he : 0 < e) (hf : field f g = lens A.c A.pos A.α A.M e)
    (hσ : σ ∈ signs) (hy : Follows (A.motion b e) 0 3 r y)
    (hs : ∀ t ∈ Icc (0:ℝ) 3, A.valid b e t (y t))
    (ho : ∀ t ∈ Icc (0:ℝ) 3, 0 < σ*(1-e/(b+e*y t)*A.M)) :
    Passage f g σ (lower A.α) (A.position b e y 0) (A.position b e y 3) := by
  have hT : (0:ℝ) < 3 := by norm_num
  have h₀ := left_mem_Icc.mpr hT.le
  have h₁ := right_mem_Icc.mpr hT.le
  have hu := point_lower A.positive (Or.inl rfl) (hs 0 h₀).1
  have hv := point_lower A.positive (Or.inr rfl) (hs 3 h₁).1
  refine ⟨hu,hv,subset_closure hu,subset_closure hv,?_,?_,?_⟩
  · rw [hf]; exact A.transversality he (Or.inl rfl) (hs 0 h₀)
  · rw [hf]; exact A.transversality he (Or.inr rfl) (hs 3 h₁)
  have hc := A.rate_cont (Scalar.on_segment hT.le hy).1 hs
  have hn (t) (ht : t ∈ Icc (0:ℝ) 3) : 0 ≤ σ*A.rate b e y t := by
    obtain ⟨a,ha,h⟩ := A.rate_factor he (hs _ ht) (ho _ ht)
    exact h.symm ▸ mul_nonneg ha.le (sweep_nonneg A.positive t)
  have hp (t) (ht : t ∈ Icc (0:ℝ) 3) (hne : t ∉ ({0,1,2,3} : Set ℝ)) :
      0 < σ*A.rate b e y t := by
    obtain ⟨a,ha,h⟩ := A.rate_factor he (hs _ ht) (ho _ ht)
    exact h.symm ▸ mul_pos ha (sweep_pos A.positive ht hne)
  have hd (t) (ht : t ∈ Icc (0:ℝ) 3) : HasDerivWithinAt (A.position b e y)
      ((σ*A.rate b e y t) • oriented f g σ (A.position b e y t)) (Icc 0 3) t := by
    rw [oriented,hf,smul_smul,show σ*A.rate b e y t*σ = A.rate b e y t from by
      rcases hσ with h | h <;> change σ = _ at h <;> rw [h] <;> ring]
    exact A.lift_derivative he hy hs ht
  have hF : Continuous (oriented f g σ) := (continuous_const (y := σ)).smul (field_smooth f g).continuous
  obtain ⟨T,φ,z,hT',hm,him,hz₀,hz₁,hz,hz'⟩ := slow_clock hT hF
    (continuousOn_const.mul hc) hn (by simp : ({0,1,2,3} : Set ℝ).Finite) hp hd
  refine ⟨T,hT',z,hz,by rw [← hz₁,hz' _ h₁],fun t ht => ?_⟩
  obtain ⟨s,hs',rfl⟩ := (show t ∈ φ '' Icc 0 3 by rw [him]; exact Ioo_subset_Icc_self ht)
  have hi : s ∈ Ioo (0:ℝ) 3 :=
    ⟨(hm.lt_iff_lt h₀ hs').mp (by rw [hz₀]; exact ht.1),(hm.lt_iff_lt hs' h₁).mp (by rw [hz₁]; exact ht.2)⟩
  rw [hz' _ hs']
  exact point_avoids A.positive hi (hs _ hs').1

end
end SmalePugh.Proof.Lens.Frame
end

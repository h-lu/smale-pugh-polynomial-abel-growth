module

public import SmalePugh.Proof.Stretch

/-!
# The endpoint of a finite trajectory, jointly in parameters and time
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped unitInterval
namespace SmalePugh.Proof.Segment
open Support
@[expose] public section

variable {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

def domain (F : P → ℝ → E → E) (r : P → E) (a : ℝ) : Set (P × ℝ) :=
  {z | ∃ x, Follows (F z.1) a z.2 (r z.1) x}

open scoped Classical
def endValue (F : P → ℝ → E → E) (r : P → E) (a : ℝ) (z : P × ℝ) : E :=
  if h : z ∈ domain F r a then (Classical.choose h) z.2 else 0

def Determinate (F : P → ℝ → E → E) (r : P → E) (a : ℝ) : Prop :=
  ∀ p b x y, Follows (F p) a b (r p) x → Follows (F p) a b (r p) y → x b = y b

variable {F : P → ℝ → E → E} {r : P → E} {p : P} {a b : ℝ} {x : ℝ → E}

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem determined (h : Determinate F r a) (hx : Follows (F p) a b (r p) x) :
    endValue F r a (p,b) = x b := by
  have hd : (p,b) ∈ domain F r a := ⟨x,hx⟩
  rw [endValue,dite_eq_left hd]
  exact h _ _ _ _ (Classical.choose_spec hd) hx

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem eqOn (h : Determinate F r a) (hx : Follows (F p) a b (r p) x) :
    EqOn (fun t => endValue F r a (p,t)) x (uIcc a b) :=
  fun _ ht => determined h (follows_mono hx ht)

def Chart (F : P → ℝ → E → E) (r : P → E) (a : ℝ) : Prop :=
  AnalyticOnNhd ℝ r univ ∧ Determinate F r a ∧
    ∃ G : (P × ℝ) × Curve E → Curve E, AnalyticOnNhd ℝ G univ ∧
      ∀ p b x (t : I), G ((p,b),x) t = unitRHS (F p) a b t (x t)

variable [CompleteSpace E] [CompleteSpace P]

theorem analytic (h : Chart F r a) {z : P × ℝ} (hz : z ∈ domain F r a) :
    domain F r a ∈ 𝓝 z ∧ AnalyticAt ℝ (endValue F r a) z := by
  obtain ⟨p,b⟩ := z
  obtain ⟨x,hx⟩ := hz
  obtain ⟨hr,hd,G,hG,he⟩ := h
  have hy := to_unit hx
  have hc : ContinuousOn (x ∘ stretch a b) I := by
    simpa only [uIcc_of_le (zero_le_one (α := ℝ))] using hy.2.1
  let y := Curve.restrict hc
  have hr' : AnalyticAt ℝ (fun z : P × ℝ => r z.1) (p,b) :=
    (hr p trivial).comp analyticAt_fst
  obtain ⟨u,hu,_,hv⟩ := Curve.solve (hG ((p,b),y) trivial) hr'
    (fun v w t ht => by rw [he,he,ht]) (Curve.eq_integral hy (he p b y) (fun _ => rfl))
  have hev : ∀ᶠ z in 𝓝 (p,b), z ∈ domain F r a ∧ endValue F r a z = u z 1 := by
    filter_upwards [hv] with z hz
    obtain ⟨v,hv',he'⟩ := from_unit
      (Curve.out_solution (F := unitRHS (F z.1) a z.2) hz (he z.1 z.2 (u z)))
    refine ⟨⟨v,hv'⟩,(determined hd hv').trans (he'.trans ?_)⟩
    exact Curve.out_mem _ (right_mem_Icc.mpr zero_le_one)
  exact ⟨hev.mono fun _ h => h.1,
    (((ContinuousMap.evalCLM ℝ (M := E) (1:I)).analyticAt _).comp hu).congr
      (hev.mono fun _ h => h.2.symm)⟩

theorem ode (h : Chart F r a) {t : ℝ} (ht : (p,t) ∈ domain F r a)
    (hb : (p,b) ∈ domain F r a) (hne : a ≠ b) (ht' : t ∈ uIcc a b) :
    HasDerivAt (fun s => endValue F r a (p,s)) (F p t (endValue F r a (p,t))) t := by
  obtain ⟨y,hy⟩ := hb
  change Follows (F p) a b (r p) y at hy
  have he := eqOn h.2.1 hy
  have han : AnalyticAt ℝ (fun s => endValue F r a (p,s)) t :=
    (analytic h ht).2.comp (analyticAt_const.prod analyticAt_id)
  have hd := han.differentiableAt.hasDerivAt
  have hd' := (hy.2.2 _ ht').congr he (he ht')
  rw [show endValue F r a (p,t) = y t from he ht',← UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_uIcc hne t ht')
    hd.hasDerivWithinAt hd']
  exact hd

theorem open_extension {S : Set ℝ} (hs : IsOpen S) (hsub : uIcc a b ⊆ S) :
    ∃ J : Set ℝ, IsOpen J ∧ OrdConnected J ∧ uIcc a b ⊆ J ∧ J ⊆ S := by
  obtain ⟨⟨u,v⟩,⟨hu,hv⟩,hl⟩ := (nhds_basis_Ioo (a ⊓ b)).mem_iff.mp
    (hs.mem_nhds (hsub (left_mem_Icc.mpr inf_le_sup)))
  obtain ⟨⟨w,y⟩,⟨hw,hy⟩,hr⟩ := (nhds_basis_Ioo (a ⊔ b)).mem_iff.mp
    (hs.mem_nhds (hsub (right_mem_Icc.mpr inf_le_sup)))
  refine ⟨Ioo u y,isOpen_Ioo,ordConnected_Ioo,Icc_subset_Ioo hu hy,?_⟩
  intro t ht
  rcases lt_or_ge t (a ⊓ b) with h | h
  · exact hl ⟨ht.1,h.trans hv⟩
  rcases le_or_gt t (a ⊔ b) with h' | h'
  · exact hsub ⟨h,h'⟩
  · exact hr ⟨hw.trans h',ht.2⟩

theorem tubes (h : Chart F r a) (hx : Follows (F p) a b (r p) x) :
    ∃ (V : Set P) (J : Set ℝ), IsOpen V ∧ p ∈ V ∧ IsOpen J ∧ OrdConnected J ∧
      uIcc a b ⊆ J ∧ V ×ˢ J ⊆ domain F r a ∧
      AnalyticOnNhd ℝ (endValue F r a) (V ×ˢ J) ∧
      ∀ v ∈ V, endValue F r a (v,a) = r v ∧ ∀ t ∈ J,
        HasDerivAt (fun s => endValue F r a (v,s)) (F v t (endValue F r a (v,t))) t := by
  have ho : IsOpen (domain F r a) := isOpen_iff_mem_nhds.mpr fun _ hz => (analytic h hz).1
  obtain ⟨V,W,hV,hW,hp,hw,hsub⟩ := generalized_tube_lemma (isCompact_singleton (x := p))
    (isCompact_uIcc (a := a) (b := b)) ho
    (by rintro ⟨v,t⟩ ⟨(hv : v = p),ht⟩; subst v; exact ⟨x,follows_mono hx ht⟩)
  obtain ⟨J,hJ,hc,hs,hj⟩ := open_extension hW hw
  have he := (prod_mono_right (s := V) hj).trans hsub
  refine ⟨V,J,hV,hp (mem_singleton _),hJ,hc,hs,he,fun _ hz => (analytic h (he hz)).2,
    fun v hv => ⟨determined h.2.1 (follows_point (F v) a (r v)),fun t ht => ?_⟩⟩
  have hh := he (show (v,t) ∈ V ×ˢ J from ⟨hv,ht⟩)
  by_cases hne : a = t
  · subst t
    obtain ⟨s,hs',has⟩ := ((eventually_mem_set.mpr (hJ.mem_nhds ht)).filter_mono
      (nhdsWithin_le_nhds (s := Ioi a)) |>.and self_mem_nhdsWithin).exists
    exact ode h hh (he (show (v,s) ∈ V ×ˢ J from ⟨hv,hs'⟩)) (ne_of_lt has) left_mem_uIcc
  · exact ode h hh hh hne right_mem_uIcc

end
end SmalePugh.Proof.Segment
end

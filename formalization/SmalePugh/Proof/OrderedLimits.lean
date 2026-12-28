module

public import SmalePugh.Proof.GraphFamily

/-!
# Ordered limits with moving points in a compact set

In the curried filter the choice of e can depend on η, and that of δ
can depend on both. A point of the compact band may move at all stages.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Compress
open Support Support.Flow Support.Lens Support.Compression Support.Planar
@[expose] public section

abbrev Stages := ℝ × ℝ × ℝ

def stages : Filter Stages :=
  (𝓝[>] (0:ℝ)).curry ((𝓝[>] (0:ℝ)).curry (𝓝[>] (0:ℝ)))

variable {ι : Type} {l : Filter ι} {v : ι → Stages}
  {η e δ Y S : ι → ℝ} {y s : ℝ} {m n : ℕ}

theorem limit_η (hv : Tendsto v l stages) : Tendsto (fun i => (v i).1) l (𝓝[>] 0) :=
  (tendsto_fst.mono_left curry_le_prod).comp hv

theorem limit_pair (hv : Tendsto v l stages) :
    Tendsto (fun i => (v i).2) l ((𝓝[>] (0:ℝ)).curry (𝓝[>] (0:ℝ))) :=
  (tendsto_snd.mono_left curry_le_prod).comp hv

theorem limit_e (hv : Tendsto v l stages) : Tendsto (fun i => (v i).2.1) l (𝓝[>] 0) :=
  (tendsto_fst.mono_left curry_le_prod).comp (limit_pair hv)

theorem limit_δ (hv : Tendsto v l stages) : Tendsto (fun i => (v i).2.2) l (𝓝[>] 0) :=
  (tendsto_snd.mono_left curry_le_prod).comp (limit_pair hv)

theorem limit_prefix (hv : Tendsto v l stages) :
    Tendsto (fun i => ((v i).1,(v i).2.1)) l ((𝓝[>] (0:ℝ)).curry (𝓝[>] (0:ℝ))) := by
  intro K hK
  rw [mem_curry_iff] at hK
  have h : ∀ᶠ w in stages, (w.1,w.2.1) ∈ K := by
    simp only [stages,eventually_curry_iff]
    exact hK.mono fun _ h => h.mono fun _ h => Eventually.of_forall fun _ => h
  exact hv.eventually h

theorem ordered_zero {X : Type} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    {g : ℝ → ℝ → X → ℝ}
    (hg : ∀ η : ℝ, 0 < η → ∀ x ∈ K,
      Tendsto (Function.uncurry (g η)) (𝓝[>] (0:ℝ) ×ˢ 𝓝 x) (𝓝 0))
    (h : Tendsto (fun i => (η i,e i)) l ((𝓝[>] (0:ℝ)).curry (𝓝[>] (0:ℝ))))
    {x : ι → X} (hx : ∀ᶠ i in l, x i ∈ K) :
    Tendsto (fun i => g (η i) (e i) (x i)) l (𝓝 0) := by
  intro U hU
  have hu : ∀ᶠ w in (𝓝[>] (0:ℝ)).curry (𝓝[>] (0:ℝ)), ∀ y ∈ K, g w.1 w.2 y ∈ U := by
    rw [eventually_curry_iff]
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact filter_uniform hK fun y hy => (hg a ha y hy).eventually hU
  exact ((h.eventually hu).and hx).mono fun _ hi => hi.1 _ hi.2

theorem kick_div (o : Bool) (hv : Tendsto v l stages) (hs : Tendsto S l (𝓝 s)) :
    Tendsto (fun i => kick o (v i).2.2 (S i)/(v i).2.1) l (𝓝 0) := by
  apply ordered_zero (g := fun e δ s => kick o δ s/e)
    (isCompact_Icc (a := s-1) (b := s+1)) _ (limit_pair hv)
    (hs.eventually (Icc_mem_nhds (by linarith) (by linarith)))
  intro e he s _
  simpa only [zero_div] using!
    (kick_limit o tendsto_fst (tendsto_snd (g := 𝓝 s))).div_const e

theorem graph_limit (m : ℕ) (hη : Tendsto η l (𝓝 0)) (hs : Tendsto S l (𝓝 s)) :
    Tendsto (fun i => graph m (η i) (S i)) l (𝓝 1) := by
  simpa only [graph,zero_mul,add_zero,one_pow] using ((hη.mul hs).const_add 1).pow m

theorem chord_limit (m : ℕ) (hη : Tendsto η l (𝓝 0)) (hs : Tendsto S l (𝓝 s)) :
    Tendsto (fun i => chord m (η i) (S i)) l (𝓝 1) := by
  simpa only [chord,sub_self,zero_mul,add_zero] using
    (((graph_limit m hη (tendsto_const_nhds (x := 1))).sub_const 1).mul hs).const_add 1

theorem log_limit : Tendsto (fun e : ℝ => Real.log (1/e)) (𝓝[>] 0) atTop := by
  simpa only [one_div] using! Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero

theorem eval_limit {f : ℝ → ℝ} (P : Realization m n f)
    (hv : Tendsto v l stages) (hs : Tendsto S l (𝓝 s)) (hy : Tendsto Y l (𝓝 y)) (σ : ℝ)
    (o : Bool) :
    Tendsto (fun i => scale o (v i).2.1 * val (P.poly (v i).1) (S i)
      (graph m (v i).1 (S i) * branchU σ o ((v i).2.1 * Y i))) l
      (𝓝 (if o then 0 else f s)) := by
  let g := fun (η e : ℝ) (x : Plane) => scale o e * val (P.poly η) x.1
    (graph m η x.1 * branchU σ o (e*x.2)) - if o then 0 else P.extn (η,x.1)
  let K := Icc (s-1) (s+1) ×ˢ Icc (y-1) (y+1)
  have hm : ∀ᶠ i in l, (S i,Y i) ∈ K :=
    (hs.eventually (Icc_mem_nhds (by linarith) (by linarith))).and
      (hy.eventually (Icc_mem_nhds (by linarith) (by linarith)))
  have hg (η : ℝ) (hη : 0 < η) (x : Plane) (_ : x ∈ K) :
      Tendsto (Function.uncurry (g η)) (𝓝[>] (0:ℝ) ×ˢ 𝓝 x) (𝓝 0) := by
    let L := 𝓝[>] (0:ℝ) ×ˢ 𝓝 x
    have he : Tendsto (fun w => w.1) L (𝓝 0) := tendsto_fst.mono_right nhdsWithin_le_nhds
    have ht : Tendsto (fun w => w.2.1) L (𝓝 x.1) := continuous_fst.continuousAt.tendsto.comp tendsto_snd
    have hh : Tendsto (fun w => w.2.2) L (𝓝 x.2) := continuous_snd.continuousAt.tendsto.comp tendsto_snd
    have h0 := he.mul hh
    rw [zero_mul] at h0
    have hu := (branchU_limit σ o).comp h0
    have hf := (show Continuous (graph m η) by unfold graph; fun_prop).continuousAt.tendsto.comp ht
    have hV := (Lens.ev_cont (P.poly η)).continuousAt.tendsto.comp (ht.prodMk_nhds (hf.mul hu))
    have hP := P.smooth.continuous.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := η)).prodMk_nhds ht)
    cases o
    · simpa only [Function.uncurry,g,scale,centerU,Bool.false_eq_true,ite_false,
        one_mul,Lens.ev,mul_one,P.eqn _ hη,sub_self,Function.comp_def] using! hV.sub hP
    · simpa only [Function.uncurry,g,scale,ite_true,sub_zero,zero_mul] using! he.mul hV
  have hh := ordered_zero (isCompact_Icc.prod isCompact_Icc) hg (limit_prefix hv) hm
  have hP := P.smooth.continuous.continuousAt.tendsto.comp
    (((limit_η hv).mono_right nhdsWithin_le_nhds).prodMk_nhds hs)
  cases o
  · simpa only [g,Bool.false_eq_true,ite_false,Function.comp_def,sub_add_cancel,
      P.limit,zero_add] using! hh.add hP
  · simpa only [g,ite_true,sub_zero] using! hh

end
end SmalePugh.Proof.Compress
end

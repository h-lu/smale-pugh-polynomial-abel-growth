module

public import SmalePugh.Proof.FreeOvals
public import SmalePugh.Proof.Factors
import Mathlib.Tactic.Linarith

/-!
# A fixed choice of coefficients with alternating variations
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Lens
open Support Support.Lens Support.Planar
@[expose] public section

variable {s α : ℝ} {n : ℕ}

theorem alternating_levels {F : ℝ → ℝ} (hs : s ≠ 0) (hα : 0 < α)
    (hF : Tendsto F (𝓝[>] 0) (𝓝 s)) {b : Fin n → ℝ} (hb : StrictMono b)
    (hu : ∀ i, b i ∈ Ioo 0 (peak α)) (hv : ∀ i, F (b i) = (-1)^(i.val+1)*s) :
    ∃ z : Fin (n+1) → ℝ, StrictMono z ∧ (∀ i, z i ∈ Ioo 0 (peak α)) ∧
      ∀ i : Fin n, F (z i.castSucc)*F (z i.succ) < 0 := by
  have he : ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ i, a < b i :=
    eventually_all.mpr fun i => mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (hu i).1)
  have hn : s*(-s) < 0 := by rw [mul_neg]; exact neg_neg_of_pos (mul_self_pos.mpr hs)
  obtain ⟨a,ha,hm,hn⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT (peak_pos hα))).and
    (he.and ((hF.mul_const (-s)).eventually (gt_mem_nhds hn)))).exists
  let z := Fin.cons (α := fun _ => ℝ) a b
  refine ⟨z,Fin.strictMono_cons.mpr ⟨hm,hb⟩,?_,?_⟩
  · intro i
    induction i using Fin.cases with
    | zero => exact ha
    | succ i => simpa only [z,Fin.cons_succ] using hu i
  intro i
  simp only [z,Fin.cons_succ,hv]
  by_cases h : i.castSucc = 0
  · have hi : i.val = 0 := congrArg Fin.val h
    simp only [h,Fin.cons_zero,hi,Nat.zero_add,pow_one,neg_one_mul]
    exact hn
  obtain ⟨j,hj⟩ := Fin.exists_succ_eq_of_ne_zero h
  have hi : i.val = j.val+1 := congrArg Fin.val hj.symm
  rw [← hj,Fin.cons_succ,hv,hi,pow_succ _ (j.val+1)]
  have hn' : (-1:ℝ)^(j.val+1)*s ≠ 0 := mul_ne_zero (by positivity) hs
  rw [mul_neg_one,neg_mul,mul_neg]
  exact neg_neg_of_pos (mul_self_pos.mpr hn')

theorem choose_variations {p : Pair} {pos : Bool} {r : ℕ} {M : ℝ}
    (hr : 2 ≤ r) (hd : DegreeLE p (allowed r pos)) (hm : Mode pos α M)
    (hn : areaLimit p pos α ≠ 0) :
    ∃ c, Data p pos r c ∧ ∃ z : Fin (r-1+1) → ℝ, StrictMono z ∧
      (∀ i, z i ∈ Ioo 0 (peak α)) ∧ ∀ i : Fin (r-1),
        oval c α (z i.castSucc)*oval c α (z i.succ) < 0 := by
  obtain ⟨c,hc⟩ := (polynomialLift p pos r hr hd).1
  obtain ⟨hv,b,hb,hu,he⟩ := freeOvals p pos r c α M hr hc hm
  obtain ⟨a,ha,_⟩ := he (fun i => (-1)^(i.val+1)*areaLimit p pos α)
  obtain ⟨d,hD,_,he'⟩ := hv a
  refine ⟨d,hD,alternating_levels hn (Frame.mk p pos α M r d hm hD).positive
    (ovalVariation p pos r d α M hD hm).1 hb hu (fun i => ?_)⟩
  rw [he' _ (hu i),ha i]

theorem sign_radius {x y : ℝ} (h : x*y < 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u v, |u-x| < ε → |v-y| < ε → u*v < 0 := by
  have hc : Continuous (fun p : ℝ × ℝ => p.1*p.2) := continuous_fst.mul continuous_snd
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp
    ((hc.continuousAt (x := (x,y))).preimage_mem_nhds (gt_mem_nhds h))
  refine ⟨ε,hε,fun u v hu hv => he (show (u,v) ∈ Metric.ball (x,y) ε from ?_)⟩
  rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq]
  exact ⟨hu,hv⟩

theorem high_bracket (A : Frame) {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < peak A.α)
    (h : oval A.c A.α a * oval A.c A.α b < 0) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ f g, field f g = lens A.c A.pos A.α A.M e →
      ∃ I R, Icc I.1 I.2 ⊆ Ioo (a/e) (b/e) ∧
        SectionMap f g (lower A.α) (height A.α e) 1 (Icc I.1 I.2) R ∧
        Bracket (fun h => R h - h) I := by
  obtain ⟨ε,hε,hsg⟩ := sign_radius h
  have he := (ovalVariation _ _ _ _ _ _ A.data A.mode).2 a b ha hab hb ε hε
  filter_upwards [he,self_mem_nhdsWithin] with e he he' f g hf
  obtain ⟨R,hR,hε'⟩ := he f g hf
  have ht : Bracket (fun h => R h-h) (a/e,b/e) :=
    ⟨div_lt_div_of_pos_right hab he',hR.2.2.1.continuousOn.sub continuousOn_id,
      hsg _ _ (hε' _ (left_mem_Icc.mpr hab.le)) (hε' _ (right_mem_Icc.mpr hab.le))⟩
  obtain ⟨I,hI,hs⟩ := trim_bracket ht
  have hm := hs.trans Ioo_subset_Icc_self
  exact ⟨I,R,hs,⟨hR.1,hR.2.1,hR.2.2.1.mono hm,fun r hr => hR.2.2.2 r (hm hr)⟩,hI⟩

end
end SmalePugh.Proof.Lens
end

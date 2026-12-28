module

public import SmalePugh.Proof.SquareLimit
import Mathlib.Tactic.Linarith

/-!
# Passage to a signed square root even at a limiting pole
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Cub
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Polynomial

theorem freq_subseq {P : ℕ → Prop} (h : ∃ᶠ n in atTop, P n) :
    ∃ l : ℕ → ℕ, StrictMono l ∧ ∀ i, P (l i) := by
  obtain ⟨k,hk,hp⟩ := frequently_iff_seq_forall.mp h
  obtain ⟨l,_,hl⟩ := strictMono_subseq_of_tendsto_atTop hk
  exact ⟨k ∘ l,hl,fun n => hp _⟩

theorem select_sign {r : ℕ → ℝ} (hn : ∀ i, r i ≠ 0) :
    ∃ (σ : ℝ) (l : ℕ → ℕ), σ ∈ signs ∧ StrictMono l ∧ ∀ i, 0 < σ*r (l i) := by
  by_cases h : ∃ᶠ n in atTop, 0 < r n
  · obtain ⟨l,hl,he⟩ := freq_subseq h
    exact ⟨1,l,by simp [signs],hl,fun i => by simpa using he i⟩
  have h' : ∀ᶠ n in atTop, r n < 0 :=
    (not_frequently.mp h).mono fun n he => lt_of_le_of_ne (le_of_not_gt he) (hn n)
  obtain ⟨l,hl,he⟩ := freq_subseq h'.frequently
  exact ⟨-1,l,by simp [signs],hl,fun i => by simpa using he i⟩

theorem rec_sigma {p : Pair} {r σ : ℝ} (hr : r ∈ closed p (-1)) (hs : 0 < σ*r)
    {t : ℝ} (ht : t ∈ segment) : 0 < σ*reciprocal p r t := by
  have hh := rec_sign hr (right_ne_zero_of_mul hs.ne') ht
  rcases mul_pos_iff.mp hs with hv|hv <;> rcases mul_pos_iff.mp hh with hw|hw
  · exact mul_pos hv.1 hw.2
  · linarith [hv.2,hw.1]
  · linarith [hv.2,hw.1]
  · exact mul_pos_of_neg_of_neg hv.1 hw.2

def signedRoot (σ : ℝ) : C(ℝ,ℝ) := ⟨fun s => σ * Real.sqrt s,by fun_prop⟩

theorem signedValue {σ x : ℝ} (hs : σ ∈ signs) (hx : 0 < σ*x) :
    signedRoot σ (x^2) = x := by
  change σ * Real.sqrt (x^2) = x
  rw [Real.sqrt_sq_eq_abs]
  rcases (show σ = 1 ∨ σ = -1 from hs) with rfl|rfl
  · rw [abs_of_pos (by linarith),one_mul]
  · rw [abs_of_neg (by linarith),neg_one_mul,neg_neg]

theorem polePassage : PolePassage := by
  intro p r u Q δ hQ he hδ hp hv hu
  have hn (n : ℕ) : r n ≠ 0 := abs_pos.mp (hδ.trans_le (hp n).2.2)
  obtain ⟨σ,k,hs,hk,hpos⟩ := select_sign hn
  have hi (n : ℕ) : (r (k n))⁻¹^2 ∈ Icc (0:ℝ) (δ⁻¹^2) := by
    refine ⟨sq_nonneg _,?_⟩
    rw [← sq_abs,abs_inv]
    exact pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le hδ
      (hp (k n)).2.2 |>.trans_eq (one_div δ) |>.trans' (one_div _).symm.le) _
  obtain ⟨z,hz,j,hj,hlim⟩ := isCompact_Icc.tendsto_subseq hi
  let l := k ∘ j
  have hl : StrictMono l := hk.comp hj
  let v := fun n => recArc (hp (l n)).2.1 (hn (l n))
  have h₁ : Tendsto (fun n => v n^2) atTop (𝓝 (radicand z Q)) :=
    recArc_square_limit (p := p ∘ l) (r := r ∘ l) (fun _ => (hp _).1) hQ
      (fun _ => (hp _).2.1) (fun _ => hn _) (hv.comp hl.tendsto_atTop) hlim
  have h₂ : Tendsto v atTop (𝓝 ((signedRoot σ).comp (radicand z Q))) := by
    refine ((ContinuousMap.continuous_postcomp (signedRoot σ)).continuousAt.tendsto.comp h₁).congr' ?_
    filter_upwards with n
    ext t
    exact signedValue hs (rec_sigma (hp (l n)).2.1 (hpos (j n)) t.property)
  have h₃ : Tendsto (fun n => constant (u (l n))*v n) atTop (𝓝 0) := by
    have hc := ((Arc.const (-1) 1 : ℝ →L[ℝ] Trace).continuous.tendsto _).comp (hu.comp hl.tendsto_atTop)
    simpa only [map_zero,zero_mul] using! hc.mul h₂
  refine ⟨l,σ,z,hl,hs,hz.1,hlim,?_,?_⟩
  · intro t ht
    let w : segment := ⟨t,segment_eq.symm ▸ ht⟩
    have hw : Continuous (fun f : Trace => f w) := by fun_prop
    rw [← show radicand z Q w = _ from radicand_apply he z w]
    exact ge_of_tendsto ((hw.tendsto _).comp h₁)
      (Eventually.of_forall fun n => sq_nonneg (v n w))
  intro ε hε
  filter_upwards [trace_uniform h₂ ε hε,trace_uniform h₃ (1/2) (by norm_num)]
    with n hε' hc' t ht
  let w : segment := ⟨t,segment_eq.symm ▸ ht⟩
  refine ⟨rec_sigma (hp (l n)).2.1 (hpos (j n)) w.property,?_,?_⟩
  · have hw := hc' w
    rw [ContinuousMap.zero_apply,sub_zero,ContinuousMap.mul_apply,constant,Arc.const_apply] at hw
    change 1/2 < 1+u (l n)*v n w
    linarith [(abs_lt.mp hw).1]
  · have hw := hε' w
    rw [ContinuousMap.comp_apply,radicand_apply he] at hw
    exact hw

end
end SmalePugh.Proof.Cub
end

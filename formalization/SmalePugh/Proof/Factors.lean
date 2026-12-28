module

public import SmalePugh.Proof.FarBrackets
import Mathlib.Tactic.Linarith

/-!
# A common multiplier for all bounded brackets and the two tails
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof
open Support Support.Planar Support.Compression
@[expose] public section

def appendInterval {n : ℕ} (I : Fin n → ℝ × ℝ) (A : ℝ × ℝ) : Fin (n+1) → ℝ × ℝ :=
  Fin.snoc (α := fun _ => ℝ × ℝ) I A

@[simp] theorem append_last {n : ℕ} (I : Fin n → ℝ × ℝ) (A : ℝ × ℝ) :
    appendInterval I A (Fin.last n) = A := Fin.snoc_last _ _

@[simp] theorem append_cast {n : ℕ} (I : Fin n → ℝ × ℝ) (A : ℝ × ℝ) (i : Fin n) :
    appendInterval I A i.castSucc = I i := Fin.snoc_castSucc _ _ _

theorem append_all {n : ℕ} {I : Fin n → ℝ × ℝ} {A : ℝ × ℝ} {P : ℝ × ℝ → Prop}
    (h : ∀ i, P (I i)) (hA : P A) : ∀ i, P (appendInterval I A i) := by
  intro i
  induction i using Fin.lastCases with
  | last => rwa [append_last]
  | cast i => rw [append_cast]; exact h i

theorem append_separated {n : ℕ} {I : Fin n → ℝ × ℝ} {A : ℝ × ℝ}
    (h : Separated I) (hA : A.1 < A.2)
    (hd : ∀ i, Disjoint (Icc (I i).1 (I i).2) (Icc A.1 A.2)) :
    Separated (appendInterval I A) := by
  refine ⟨append_all (P := fun B => B.1 < B.2) h.1 hA,?_⟩
  intro i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp only [append_last,append_cast] <;> intro hne
  · exact (hne rfl).elim
  · exact (hd _).symm
  · exact hd _
  · exact h.2 _ _ fun he => hne (congrArg Fin.castSucc he)

theorem disjoint_intervals {a b c d : ℝ} (h : b < c) : Disjoint (Icc a b) (Icc c d) :=
  disjoint_left.mpr fun _ ha hb => h.not_ge (hb.1.trans ha.2)

theorem bounded_intervals {n : ℕ} (I : Fin n → ℝ × ℝ) (L : ℝ) :
    ∃ M : ℝ, 0 < M ∧ L ≤ M ∧ ∀ i, -M ≤ (I i).1 ∧ (I i).2 ≤ M := by
  obtain ⟨a,ha⟩ := Finite.bddAbove_range (fun i => -(I i).1)
  obtain ⟨b,hb⟩ := Finite.bddAbove_range (fun i => (I i).2)
  obtain ⟨M,hM⟩ := exists_gt (max (max a b) (max 0 L))
  simp only [max_lt_iff] at hM
  exact ⟨M,hM.2.1,hM.2.2.le,fun i => ⟨neg_le.mp ((ha (mem_range_self i)).trans hM.1.1.le),
    (hb (mem_range_self i)).trans hM.1.2.le⟩⟩

namespace Compress

theorem factorBrackets : FactorBrackets := by
  intro p N s hs ε hε
  obtain ⟨δ,hδ,hδε,hm,_,I,hI,hb⟩ := prepare p false N s hs univ isOpen_univ
    (fun _ => mem_univ _) ε hε
  let q₀ : Pair := (p.1,p.2 + Polynomial.C δ)
  refine ⟨δ,hδ,hδε,hm,q_zero _,q_one _,?_⟩
  intro L
  obtain ⟨M,hM,hLM,hbound⟩ := bounded_intervals I L
  have hbounded : ∀ᶠ τ in 𝓝 0, ∀ i, ∃ σ T, Factored q₀ τ σ (I i) T := by
    apply eventually_all.mpr
    intro i
    obtain ⟨_,l,u,_,hsg,_,T,hT⟩ := hb i
    exact bounded_factor hsg hT
  have hp := tail_bracket hm (σ := 1) (by simp [signs]) M
  have hn := tail_bracket hm (σ := -1) (by simp [signs]) M
  obtain ⟨τ,hτ,hbnd,hpos,hneg,hsmall⟩ := ((small_opposite hm).and_eventually
    (hbounded.and (hp.and (hn.and (eventually_mem_set.mpr (Ioo_mem_nhds
      (neg_neg_of_pos hε) hε)))))).exists
  obtain ⟨A,Ta,ha,hA⟩ := hpos hτ
  obtain ⟨B,Tb,hb,hB⟩ := hneg hτ
  have ha' := ha.2.1.1
  have hb' := hb.2.1.1
  have hma : M < A.1 := by simpa using hA _ (left_mem_Icc.mpr ha'.le)
  have hmb : B.2 < -M := by
    have h := hB _ (right_mem_Icc.mpr hb'.le)
    linarith
  have hi := append_separated hI ha'
    (fun i => disjoint_intervals ((hbound i).2.trans_lt hma))
  have hj := append_separated hi hb' (append_all (P := fun J =>
    Disjoint (Icc J.1 J.2) (Icc B.1 B.2)) (fun i =>
      (disjoint_intervals (hmb.trans_le (hbound i).1)).symm)
    (disjoint_intervals (show B.2 < A.1 by linarith)).symm)
  let P := fun J => ∃ σ T, Factored q₀ τ σ J T
  exact ⟨τ,hτ,abs_lt.mpr hsmall,_,hj,
    append_all (P := P) (append_all (P := P) hbnd ⟨_,_,ha⟩) ⟨_,_,hb⟩,
    ⟨(Fin.last N).castSucc,by simpa using hLM.trans_lt hma⟩,
    ⟨Fin.last (N+1),by simpa using hmb.trans_le (neg_le_neg hLM)⟩⟩

end Compress
end
end SmalePugh.Proof
end

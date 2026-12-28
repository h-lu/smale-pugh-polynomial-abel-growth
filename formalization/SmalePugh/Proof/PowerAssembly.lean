module

public import SmalePugh.Proof.PowerBracket
public import SmalePugh.Proof.Denominators
import Mathlib.Tactic.Linarith

/-!
# Accumulating fractions without losing the leading power
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Fusion
open SmalePugh.Support.Growth
@[expose] public section


variable {first : Bool} {m L h : ℕ} {t x : ℝ}

def Accumulated (first : Bool) (m L : ℕ) (t : ℝ) : Prop :=
  let a := L * bias first + κ first * t
  a ≤ bias first ∧ Represents first (16^L) m (2*L) (power a)

theorem start_power (hel : ElementaryPowers) (first : Bool) (hm : 4 ≤ m) :
    Accumulated first m 2 1 := by
  have hx : offset first (1/4) ≠ offset first (3/4) := by
    cases first <;> norm_num [offset,bias,κ]
  have he : (2:ℕ) * bias first + κ first * 1 =
      offset first (1/4) + offset first (3/4) := by unfold offset; push_cast; ring
  constructor
  · cases first <;> norm_num [bias,κ]
  · rw [he]
    exact rep_larger (power_lie (rep_fraction hel first (quarter hm))
      (rep_fraction hel first (three_quarters hm)) hx) (by decide) le_rfl

theorem Accumulated.more (h : Accumulated first m L t) (hel : ElementaryPowers)
    (hx : Fraction m x) : Accumulated first m (L+1) (t+x) := by
  obtain ⟨ha,hb⟩ := h
  obtain ⟨h₁,h₂⟩ := offset_range first hx
  have he : ((L+1 : ℕ):ℝ)*bias first + κ first * (t+x) =
      L*bias first + κ first*t + offset first x := by unfold offset; push_cast; ring
  unfold Accumulated
  rw [he,Nat.mul_add,mul_one]
  refine ⟨(add_le_of_nonpos_right h₂.le).trans ha,
    rep_larger (power_lie hb (rep_fraction hel first hx) (ha.trans_lt h₁).ne) ?_ le_rfl⟩
  have := Nat.one_le_pow L 16 (by decide)
  rw [pow_succ]
  omega

theorem Accumulated.sum (h : Accumulated first m L t) (hel : ElementaryPowers)
    {ι : Type} (I : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ I, Fraction m (f i)) :
    Accumulated first m (L+I.card) (t+∑ i ∈ I, f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using h
  | @insert i I hi ih =>
    rw [Finset.card_insert_of_notMem hi,Finset.sum_insert hi,
      ← Nat.add_assoc,add_comm (f i),← add_assoc]
    exact (ih fun j hj => hf j (Finset.mem_insert_of_mem hj)).more hel (hf _ (by simp))

theorem Accumulated.repeat (h : Accumulated first m L t) (hel : ElementaryPowers)
    (hx : Fraction m x) (k : ℕ) :
    Accumulated first m (L+k) (t+k*x) := by
  simpa only [Finset.card_range,Finset.sum_const,nsmul_eq_mul] using
    h.sum hel (Finset.range k) (fun _ => x) (fun _ _ => hx)

def residue (h : ℕ) := ∑ i : Fin h, 1/(2*(denom h i:ℝ))
def total (h : ℕ) := 1 + residue h + ((h:ℝ)+1)/2 + h

theorem assembled_digits (hel : ElementaryPowers) (first : Bool) (hh : 0 < h)
    (d : ∀ i, Fin (denom h i)) :
    Accumulated first (cap h) (2+h)
      (1+residue h+∑ i, ((d i).val:ℝ) / denom h i) := by
  let f (i : Fin h) := ((2*(d i).val+1:ℕ):ℝ)/(2*denom h i:ℕ)
  have hf (i : Fin h) : Fraction (cap h) (f i) := by
    have hi := (d i).isLt
    exact ⟨2*(d i).val+1,2*denom h i,by omega,⟨denom h i,by omega⟩,⟨_,rfl⟩,
      by omega,denom_bound _,rfl⟩
  have hg (i : Fin h) : f i = 1/(2*(denom h i:ℝ)) + (d i).val/(denom h i:ℝ) := by
    have hi := denom_pos i
    unfold f
    push_cast
    field_simp
    ring
  have hk := (start_power hel first (cap_ge hh)).sum hel Finset.univ f (fun i _ => hf i)
  simpa only [hg,Finset.sum_add_distrib,← add_assoc,residue,Finset.card_univ,Fintype.card_fin] using hk

theorem pad_amount {w : ℕ} (hw : w < h) (ν : ℝ) (hν : ν ∈ ({-1,0,1} : Set ℝ)) :
    ∃ a b : ℕ, a+b=h+1 ∧ (b:ℝ) + w = h + ν := by
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hν
  rcases hν with rfl|rfl|rfl
  · refine ⟨w+2,h-(w+1),by omega,?_⟩
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  · refine ⟨w+1,h-w,by omega,?_⟩
    rw [Nat.cast_sub (by omega)]
    ring
  · refine ⟨w,h+1-w,by omega,?_⟩
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring

end
end SmalePugh.Proof.Fusion
end

module

public import SmalePugh.Support.Compression
public import SmalePugh.Proof.Pascal

/-!
# Counting the independent restricted powers
-/

set_option autoImplicit false
noncomputable section
namespace SmalePugh.Proof.Compress
open Support.Compression
@[expose] public section

variable {m n : ℕ}

abbrev Index (m n : ℕ) := Σ i : Fin m, Fin (n - i.val + 1)

def exponent (v : Index m n) : ℕ := v.1.val + m*v.2.val

theorem index_card (hm : m ≤ n) : Fintype.card (Index m n) = capacity n m := by
  simp only [Index,Fintype.card_sigma,Fintype.card_fin,capacity]
  rw [Fin.sum_univ_eq_sum_range (fun i => n-i+1)]
  suffices (∑ i ∈ Finset.range m, (n-i+1)) + Nat.choose (n-m+2) 2 =
      Nat.choose (n+2) 2 by omega
  induction m with
  | zero => simp
  | succ m ih =>
    have h := Nat.choose_succ_succ (n-m+1) 1
    rw [Nat.choose_one_right] at h
    rw [Finset.sum_range_succ, add_assoc,show n-(m+1)+2 = n-m+1 by omega,← h]
    exact ih (by omega)

theorem exponent_injective : Function.Injective (@exponent m n) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  change i.val + m*j.val = k.val + m*l.val at h
  have he := congrArg (· % m) h
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt k.isLt] at he
  have : i = k := Fin.ext he
  subst k
  have : j = l := Fin.ext (Nat.eq_of_mul_eq_mul_left (Nat.zero_le _ |>.trans_lt i.isLt)
    (Nat.add_left_cancel h))
  rw [this]

theorem jet (hm : m ≤ n) {b : ℕ} (hb : b < capacity n m) :
    ∃ (w : Index m n → ℝ) (R : Polynomial ℝ), ∀ x : ℝ,
      (∑ i, w i * (1+x)^(exponent i)) = x^b + x^(capacity n m) * R.eval x := by
  let e := Fintype.equivFinOfCardEq (index_card hm)
  obtain ⟨w,R,h⟩ := match_jet (exponent_injective.comp e.symm.injective) hb
  refine ⟨w ∘ e,R,fun x => ?_⟩
  rw [← h,← Equiv.sum_comp e]
  simp

end
end SmalePugh.Proof.Compress
end

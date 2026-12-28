module

public import SmalePugh.Proof.ScaleBrackets
public import SmalePugh.Proof.PassageLimit
import Mathlib.Tactic.Linarith

/-!
# Signed changes of state and strict signs of the two-shot displacement
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Generic
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Kinetics Scalar

structure StateChart (p : Pair) (F X : RHS) (κ : ℝ) : Prop where
  equal : ∀ z > 0, X 0 z = X 1 z
  strict : ∀ t ∈ Icc (0:ℝ) 1, StrictMonoOn (fun z => κ * X t z) (Ioi 0)
  solves : ∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1,
    ∀ z : ℝ, ∀ Z : ℝ → ℝ, Follows F a b z Z → (∀ t, 0 < Z t) →
    Solves p a b (X a z) (fun t => X t (Z t))

def Slot (S : Strip) (X : RHS) (z : ℝ) := X 0 z ∈ S.C

variable {p : Pair} {k : Cut} {F X : RHS} {κ z : ℝ} {S : Strip} {Z : Bool → ℝ → ℝ}

theorem Cut.a_mem (k : Cut) (l : Bool) : k.a l ∈ Icc (0:ℝ) 1 := by
  unfold a edge
  split
  · split <;> simp
  · exact k.mem

theorem Cut.b_mem (k : Cut) (l : Bool) : k.b l ∈ Icc (0:ℝ) 1 := by
  unfold b edge
  split
  · exact k.mem
  · split <;> simp

theorem StateChart.same_a (h : StateChart p F X κ) (k : Cut) (hz : 0 < z) (l : Bool) :
    X (k.a l) z = X (k.a true) z := by
  cases l <;> cases hi : k.inward <;> simp [Cut.a,edge,hi,h.equal z hz]

theorem StateChart.same_b (h : StateChart p F X κ) (k : Cut) (hz : 0 < z) (l : Bool) :
    X (k.b l) z = X (k.b true) z := by
  cases l <;> cases hi : k.inward <;> simp [Cut.b,edge,hi,h.equal z hz]

theorem StateChart.shoot (h : StateChart p F X κ) (hz : 0 < z)
    (hZ : ∀ l, Follows F (k.a l) (k.b l) z (Z l) ∧ ∀ t, 0 < Z l t)
    (hs : Slot S X z) (ht : Slot S X (Z true (k.b true))) (hu : S.D = univ) :
    Fits p k S (X (k.a true) z) ∧ gap p k (X (k.a true) z) =
      X (k.b true) (Z true (k.b true)) - X (k.b true) (Z false (k.b false)) := by
  rw [← h.same_b k ((hZ false).2 (k.b false)) false]
  apply build_fits (u := fun l t => X t (Z l t))
  · intro l
    rw [← h.same_a k hz l]
    exact h.solves _ (k.a_mem l) _ (k.b_mem l) _ _ (hZ l).1 (hZ l).2
  · cases hi : k.inward
    · simpa only [Slot,Cut.b,hi,edge,Bool.false_eq_true,ite_false,ite_true] using ht
    · have he := (hZ true).1
      simp only [Cut.a,hi,edge,ite_true] at he
      change X 0 (Z true 0) ∈ S.C
      rw [he.1]
      exact hs
  · simp [hu]

theorem signed_strict {f : ℝ → ℝ} {x y c : ℝ}
    (hf : StrictMonoOn (fun u => κ*f u) (Ioi 0)) (hx : 0 < x) (hy : 0 < y)
    (h : 0 < c * (x - y)) : 0 < (c*κ) * (f x-f y) := by
  rw [mul_assoc,mul_sub]
  rcases mul_pos_iff.mp h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact mul_pos h₁ (sub_pos.mpr (hf hy hx (sub_pos.mp h₂)))
  exact mul_pos_of_neg_of_neg h₁ (sub_neg.mpr (hf hx hy (sub_neg.mp h₂)))

theorem chart_ordered {u : ℕ → ℝ} {f : ℝ → ℝ} (n : ℕ)
    (hf : StrictMonoOn (fun z => κ*f z) (Ioi 0)) (hu : StrictMono u) (hp : ∀ j, 0 < u j) :
    Ordered n (fun j => f (u j)) := by
  rcases le_total 0 κ with h|h
  · exact Or.inl (fun i _ j _ hij => lt_of_mul_lt_mul_left (hf (hp i) (hp j) (hu hij)) h)
  exact Or.inr (fun i _ j _ hij => by
    by_contra! h'
    exact (hf (hp i) (hp j) (hu hij)).not_ge (mul_le_mul_of_nonpos_left h' h))

theorem consecutive {x y c : ℝ} {j : ℕ} (hx : 0 < ((-1:ℝ)^j*c)*x)
    (hy : 0 < ((-1:ℝ)^(j+1)*c)*y) : x*y < 0 := by
  rw [pow_succ,mul_neg_one,neg_mul,neg_mul,neg_pos] at hy
  have h := mul_neg_of_pos_of_neg hx hy
  rw [mul_mul_mul_comm,← sq] at h
  exact neg_of_mul_neg_right h (sq_nonneg _)

end
end SmalePugh.Proof.Generic
end

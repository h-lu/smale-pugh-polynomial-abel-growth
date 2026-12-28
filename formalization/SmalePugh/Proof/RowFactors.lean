module

public import SmalePugh.Proof.RowSpan
import Mathlib.Tactic.Linarith

/-!
# Separating the two rows with one partition of the prescribed energy
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Fusion
open SmalePugh.Support.Growth
@[expose] public section


open Multiset Polynomial

theorem coeff_total {κ : Type} (s : Finset κ) (p : κ → RatPoly) (n : ℕ) :
    (∑ k ∈ s, p k).coeff n = ∑ k ∈ s, (p k).coeff n :=
  _root_.map_sum (lcoeff ℚ n) _ _

theorem tone_coeff {n k : ℕ} (hk : k < n) (p q : RatPoly) :
    (tone k * q * p).coeff n =
      ((k+1 : ℕ) : ℚ) * (q*p).coeff (n-(k+1)) := by
  rw [tone, mul_assoc, mul_assoc, coeff_C_mul, coeff_X_pow_mul', ite_eq_left (show k+1 ≤ n from hk)]

theorem residual_closed (s : ℕ) (A : Ends) (J : Tokens) (n : ℕ)
    (h : mass Nat.succ J + n ≤ s) :
    generated (residual s) (fun B => (opened A J B).coeff n) := by
  induction A using Multiset.case_strongInductionOn generalizing J n with
  | h₀ => exact initial_residual _ _ _ h
  | h₁ x A ih =>
    simp only [opened_cut n x A J, coeff_add, coeff_draw, coeff_total]
    apply generated.plus
    · apply generated.each A (fun y r B => (along x y * opened r J B).coeff n)
      intro y r hr
      apply generated.polymul (P := opened r J)
      intro j hj
      exact ih r (by rw [hr]; exact le_of_lt (lt_cons_self _ _)) J j (by omega)
    · apply generated.total (Finset.range n)
        (fun k B => (tone k * mode k x * opened A (k ::ₘ J) B).coeff n)
      intro k hk
      have hkn := Finset.mem_range.mp hk
      simp only [tone_coeff hkn]
      apply generated.scale
      apply generated.polymul (P := opened A (k ::ₘ J))
      intro j hj
      apply ih A le_rfl
      rw [mass_cons]
      omega

def sectionPoly (A B : Ends) : RatPoly :=
  wick bond (A.map (Prod.mk false) + B.map (Prod.mk true))

theorem row_span (s : ℕ) (A : Ends) :
    generated (residual s) (fun B => (sectionPoly A B).coeff s) := by
  simp only [sectionPoly, ← opened_initial]
  exact residual_closed s A 0 s (by simp)

def active (s : ℕ) (i : Slot s) (A : Ends) : ℚ := (row_span s A).choose i

theorem separate (s : ℕ) (A B : Ends) :
    (sectionPoly A B).coeff s =
    ∑ j : Side s, ∑ p : Nat.Partition s, active s (j,p) A * residual s (j,p) B := by
  simpa only [active, Fintype.sum_prod_type] using (row_span s A).choose_spec B

end
end SmalePugh.Proof.Fusion
end

module

public import SmalePugh.Proof.ChartAlternation
import Mathlib.Tactic.Linarith

/-!
# Reciprocal coordinates for a prescribed cubic coefficient
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Generic
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Kinetics Real Polynomial

variable {g H B : Polynomial ℝ} {N σ a b z : ℝ} {Z : ℝ → ℝ}

def firstB (H : Polynomial ℝ) (N σ : ℝ) :=
  C (-σ/√N)*H.derivative

def firstX (H : Polynomial ℝ) (N σ t z : ℝ) :=
  σ * (√N / (z + H.eval t))

theorem first_solution (hn : 0 < N) (hσ : σ ∈ signs)
    (hh : ∀ t ∈ uIcc a b, 0 ≤ H.eval t)
    (h : Follows (singleF true g H N) a b z Z) (hp : ∀ t ∈ uIcc a b, 0 < Z t) :
    Solves (g,firstB H N σ) a b (firstX H N σ a z) (fun t => firstX H N σ t (Z t)) := by
  have h₁ (t) (ht : t ∈ uIcc a b) := add_pos_of_pos_of_nonneg (hp t ht) (hh t ht)
  refine ⟨by simp only [h.1],continuousOn_const.mul
    (continuousOn_const.div (h.2.1.add H.continuous.continuousOn) (fun t ht => (h₁ t ht).ne')),?_⟩
  intro t ht
  have he := (((h.2.2 t ht).add (H.hasDerivAt t).hasDerivWithinAt).inv
    (h₁ t ht).ne').const_mul √N
  convert he.const_mul σ using 1
  · ext
    simp [firstX,div_eq_mul_inv]
  simp [velocity,firstB,firstX,singleF,kernel]
  have hv := h₁ t ht
  have hx := sqrt_pos_of_pos hn
  rcases sign_cases hσ with rfl|rfl <;> field_simp <;> nlinarith [congrArg (fun x => g.eval t * x) (sq_sqrt hn.le)]

theorem first_chart (g : Polynomial ℝ) (hn : 0 < N) (hσ : σ ∈ signs)
    (hh : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ H.eval t)
    (he : H.eval 0 = H.eval 1) :
    StateChart (g,firstB H N σ) (kernelField true (fun t => -N * g.eval t) H.eval)
      (firstX H N σ) (-σ) := by
  refine ⟨fun z _ => by simp [firstX,he],?_,?_⟩
  · intro t ht u hu v hv huv
    have hp := add_pos_of_pos_of_nonneg (show 0 < u from hu) (hh t ht)
    simp only [firstX,neg_mul,← mul_assoc,sq_sign hσ,one_mul,neg_lt_neg_iff]
    exact div_lt_div_of_pos_left (sqrt_pos_of_pos hn) hp (by linarith)
  intro a ha b hb z Z hZ hz
  exact first_solution hn hσ (fun _ ht => hh _ (uIcc_subset_Icc ha hb ht)) hZ
    (fun t _ => hz t)

theorem first_slot (hn : 0 < N) (hσ : σ ∈ signs) (hh : 0 ≤ H.eval 0)
    (hz : 0 < z) : Slot (outer σ 0) (firstX H N σ) z := by
  change 0 < σ * (σ * (√N/(z+H.eval 0)))
  rw [← mul_assoc,sq_sign hσ,one_mul]
  positivity

end
end SmalePugh.Proof.Generic
end

module

public import SmalePugh.Proof.GridLayers
import Mathlib.Tactic.Linarith

/-!
# Recursive square-grid fusion with no circuit-sharing discount
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Fusion
open SmalePugh.Support.Growth
@[expose] public section


open Fintype (card)

theorem grid_formula (l n B : ℕ) (V K : Type)
    [Fintype V] [Fintype K] [DecidableEq V] [DecidableEq K]
    (hV : card V = width l) (hK : Even (card K))
    (s : Shape) (hs : WellFormed s) :
    ∃ t : Shape, WellFormed t ∧ R t = card V * R s ∧
      Real.log (S t) ≤ Real.log (S s) + price l (card (Edge V K)) B ∧
      Handles V K n B s t := by
  induction l generalizing V K s with
  | zero =>
    let m := card (Edge V K)
    refine ⟨(radix m B,card V)::s, well_cons (radix_pos _ _) ⟨1,hV⟩ hs,
      rfl, ?_, finish_grid _ _ _ _ _⟩
    rw [log_cons (radix_pos _ _) hs]
    have hp : 0 ≤ Real.log (2*(B:ℝ)+1) :=
      Real.log_nonneg (by linarith [(Nat.cast_nonneg (α := ℝ) B)])
    apply add_le_add_right
    apply (log_radix m B).trans
    change _ ≤ price 0 m B
    unfold price
    rw [pow_zero, div_one, div_one]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hp, Real.sqrt_nonneg ((m:ℝ)*B)]
  | succ l ih =>
    obtain ⟨p,hp⟩ := hK
    let Q := Fin (width l)
    let P := Fin p
    have hQ : card Q = width l := Fintype.card_fin _
    have hP : card P = p := Fintype.card_fin _
    let H : Q × Q ≃ V := Fintype.equivOfCardEq (by
      rw [Fintype.card_prod, hQ, hV, width_step])
    let L : Bool × P ≃ K := Fintype.equivOfCardEq (by
      rw [Fintype.card_prod, Fintype.card_bool, hP, hp, two_mul])
    let b := card (Q × V × K)
    let m := card (Panel Q P)
    have hb : b * width l = 2*m := by
      simp only [b, m, Links, Fintype.card_prod, hQ, hP, hV, width_step, hp]
      ring
    have hm : card (Edge V K) = 2*m := by
      rw [← Fintype.card_congr (wiring H L), Fintype.card_prod, Fintype.card_bool, mul_comm]
    have hk : Even (card (Links Q P)) := by
      change Even (card (Q × Q × P))
      rw [Fintype.card_prod, hQ]
      obtain ⟨u,hu⟩ := width_even l
      refine ⟨u * card (Q × P), ?_⟩
      rw [← add_mul]
      exact congrArg (· * card (Q × P)) hu
    have hw := well_cons (r := card Q) (radix_pos b B) ⟨2^l,hQ⟩ hs
    obtain ⟨t,ht,hR,hS,hf⟩ := ih Q (Links Q P) hQ hk _ hw
    refine ⟨addWidth m B t, addWidth_well _ _ ht, ?_, ?_, layer_grid H L hf⟩
    · change 1*(1*R t) = _
      rw [one_mul, one_mul, hR]
      change card Q * (card Q * R s) = _
      rw [hQ, hV, width_step, mul_assoc]
    · rw [log_addWidth m B ht, hm]
      rw [log_cons (radix_pos _ _) hs] at hS
      change Real.log (S t) ≤ Real.log (S s) + Real.log (radix b B) + price l m B at hS
      linarith [price_step l b m B hb, log_radix b B]

end
end SmalePugh.Proof.Fusion
end

module

public import SmalePugh.Proof.InnerShooting
import Mathlib.Tactic.Linarith

/-!
# Simultaneous alternating brackets in the small strip
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Scales
open SmalePugh.Support
@[expose] public section


open Generic Nodes Polynomial Kinetics Gaps Support.Growth Real

theorem finite_pattern {p : Pair} {k : Cut} {S : Strip} {L : ℕ} {κ c : ℝ}
    {x : Fin (L+1) → ℝ} (h : StrictMono (fun j => κ*x j))
    (he : ∀ j, Fits p k S (x j) ∧ 0 < ((-1:ℝ)^j.val*c)*gap p k (x j)) :
    Pattern p S L := by
  let u := fun j => x ⟨min j L,by omega⟩
  have hx (j : ℕ) (hj : j ≤ L) : u j = x ⟨j,Nat.lt_succ_of_le hj⟩ :=
    congrArg x (Fin.ext (min_eq_left hj))
  have hs : StrictMonoOn (fun j => κ*u j) (Iic L) := by
    intro i hi j hj hij
    dsimp only
    rw [hx i hi,hx j hj]
    exact h (show (⟨i,Nat.lt_succ_of_le hi⟩ : Fin (L+1)) < ⟨j,Nat.lt_succ_of_le hj⟩ from hij)
  have hu (j : ℕ) (hj : j ≤ L) : Fits p k S (u j) ∧ 0 < ((-1:ℝ)^j*c)*gap p k (u j) := by
    rw [hx j hj]; exact he ⟨j,Nat.lt_succ_of_le hj⟩
  refine ⟨k,u,?_,fun j hj => (hu j hj).1,fun j hj =>
    consecutive (hu j hj.le).2 (hu (j+1) hj).2⟩
  rcases le_total 0 κ with hκ|hκ
  · exact Or.inl fun _ hi _ hj hij => lt_of_mul_lt_mul_left (hs hi hj hij) hκ
  exact Or.inr fun _ hi _ hj hij => by
    by_contra! hg
    exact (hs hi hj hij).not_ge (mul_le_mul_of_nonpos_left hg hκ)

namespace Chosen
variable {d : Construction} (a : Chosen d) {z r : ℝ}

theorem highU_drift (i : Bool) (hz : d.Z < z) :
    ∀ᶠ δ in pointFilter, Derives (a.highU i z δ)
      (fun t => drift (a.pair δ) (sgn i) t (a.highU i z δ t)) unitSeg := by
  filter_upwards [a.offset_actual i (d.hZ.trans hz),a.highU_large i hz,
    (d.τ_small.pow 2).eventually (gt_mem_nhds (by simpa using d.hZ))] with δ hy hh hτ t ht
  have he : d.τ δ ^ 2 ≤ a.highU i z δ t := (hτ.trans (hh t ht)).le
  let D := d.drive δ (a.v δ) i z
  convert (D.F.hasDerivAt t).hasDerivWithinAt.add ((hy t ht).const_mul (2*d.h δ)) using 1
  · rfl
  change -2*(d.eqn δ (a.v δ)).1.eval t - 2*sgn i*(d.eqn δ (a.v δ)).2.eval t *
    √(a.highU i z δ t) = D.F.derivative.eval t + 2*d.h δ *
    (D.A.eval t+D.B.eval t*floorRoot (d.τ δ) (a.highU i z δ t))
  rw [floor_eq he,d.A_law δ (a.v δ) i z]
  unfold D
  linear_combination 2*√(a.highU i z δ t) * d.B_law δ (a.v δ) i z t

def smallInput (i : Bool) (δ : ℝ) (j : Fin (d.L+1)) :=
  inverse (sgn i) (d.sm.w j+(d.P δ).eval 0 ^ 2)

theorem small_order (d : Construction) (i : Bool) (δ : ℝ) :
    StrictMono (fun j => -sgn i*smallInput (d := d) i δ j) := by
  intro u v huv
  have hp (j) : 0 < d.sm.w j+(d.P δ).eval 0 ^ 2 :=
    add_pos_of_pos_of_nonneg (d.hZ.trans (d.sm.high j)) (sq_nonneg _)
  exact inverse_strict (sgn_mem i) (hp u) (hp v) (add_lt_add_left (d.sm.order huv) _)

theorem small_sign (i : Bool) (j : Fin (d.L+1)) (hr : 0 < r) (hh : 1 < r*√d.Z) :
    ∀ᶠ δ in pointFilter, Fits (a.pair δ) fullCut (inner (sgn i) r)
      (smallInput (d := d) i δ j) ∧ 0 < ((-1:ℝ)^j.val * 1) *
      gap (a.pair δ) fullCut (smallInput (d := d) i δ j) := by
  filter_upwards [a.highU_large i (d.sm.high j),a.highU_drift i (d.sm.high j),
    a.highU_test i j,self_mem_nhdsWithin] with δ hu hd ht hp
  have he := inner_test (sgn_mem i) d.hZ hr hh hu hd ht
  rw [a.highU_start _ _ hp,mul_assoc _ (-sgn i) (-sgn i),neg_mul_neg,sq_sign (sgn_mem i)] at he
  exact he

theorem small_patterns (i : Bool) (hr : 0 < r) (hh : 1 < r*√d.Z) :
    ∀ᶠ δ in pointFilter, Pattern (a.pair δ) (inner (sgn i) r) d.L := by
  filter_upwards [eventually_all.mpr (fun j => a.small_sign i j hr hh)] with δ he
  exact finite_pattern (small_order d i δ) he

end Chosen

end
end SmalePugh.Proof.Scales
end

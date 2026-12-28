module

public import SmalePugh.Proof.LevelDirections
public import SmalePugh.Proof.CardinalPolynomials
import Mathlib.Tactic.Linarith

/-!
# Continuity of bounded-degree polynomial reconstruction and differentiation
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Scales
open SmalePugh.Support
@[expose] public section


open Polynomial Kinetics

variable {ι α : Type} [DecidableEq ι] [Fintype ι] {l : Filter α}
  {x : ι → ℝ} {t : ℝ} {A : α → Polynomial ℝ} {P : Polynomial ℝ} {n : ℕ}

def interpolate (x v : ι → ℝ) : Polynomial ℝ :=
  ∑ i, C (v i) * cardPoly x i

theorem interp_degree (x v : ι → ℝ) :
    (interpolate x v).natDegree ≤ Fintype.card ι-1 :=
  natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_C_mul_le _ _).trans (cardPoly_degree x i)

theorem interp_at (hx : Function.Injective x) (v : ι → ℝ) (i : ι) :
    (interpolate x v).eval (x i) = v i := by
  rw [interpolate,eval_finsetSum,Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp [cardPoly_self hx]
  intro j _ hj
  simp [cardPoly_other _ hj.symm]

theorem interp_eq (hx : Function.Injective x) (hp : P.natDegree < Fintype.card ι) :
    interpolate x (fun i => P.eval (x i)) = P := by
  apply sub_eq_zero.mp
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hx
    (fun i => by rw [eval_sub,interp_at hx,sub_self]) ?_
  exact (natDegree_sub_le _ _).trans_lt (max_lt
    ((interp_degree _ _).trans_lt (by omega)) hp)

structure PolyLimit (l : Filter α) (A : α → Polynomial ℝ) (P : Polynomial ℝ) (n : ℕ) : Prop where
  deg : P.natDegree ≤ n
  bound : ∀ᶠ i in l, (A i).natDegree ≤ n
  limit : ∀ t : ℝ, Tendsto (fun i => (A i).eval t) l (𝓝 (P.eval t))

theorem PolyLimit.coeff (h : PolyLimit l A P n) (j : ℕ) :
    Tendsto (fun i => (A i).coeff j) l (𝓝 (P.coeff j)) := by
  let x := fun i : Fin (n+1) => (i.val:ℝ)
  have hx : Function.Injective x := fun _ _ he => Fin.ext (Nat.cast_injective he)
  have he {Q : Polynomial ℝ} (hq : Q.natDegree ≤ n) :
      Q.coeff j = ∑ i, Q.eval (x i) * (cardPoly x i).coeff j := by
    have ht := congrArg (fun p : Polynomial ℝ => p.coeff j)
      (interp_eq hx (P := Q) (by simpa using hq))
    simpa only [interpolate,finsetSum_coeff,coeff_C_mul] using ht.symm
  rw [he h.deg]
  exact (tendsto_finsetSum _ fun i _ => (h.limit (x i)).mul_const
    ((cardPoly x i).coeff j)).congr' (h.bound.mono fun _ h' => (he h').symm)

theorem PolyLimit.along {v : α → ℝ} (h : PolyLimit l A P n) (hv : Tendsto v l (𝓝 t)) :
    Tendsto (fun i => (A i).eval (v i)) l (𝓝 (P.eval t)) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le h.deg)]
  exact (tendsto_finsetSum _ fun j _ => (h.coeff j).mul (hv.pow j)).congr'
    (h.bound.mono fun i hi => (eval_eq_sum_range' (Nat.lt_succ_of_le hi) (v i)).symm)

theorem PolyLimit.derivative (h : PolyLimit l A P n) :
    PolyLimit l (fun i => (A i).derivative) P.derivative n := by
  have hp : P.derivative.natDegree ≤ n := by
    rw [natDegree_derivative]; exact (Nat.sub_le _ _).trans h.deg
  have hb : ∀ᶠ i in l, (A i).derivative.natDegree ≤ n :=
    h.bound.mono fun i hi => by rw [natDegree_derivative]; exact (Nat.sub_le _ _).trans hi
  refine ⟨hp,hb,fun t => ?_⟩
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hp)]
  have hh (j : ℕ) : Tendsto (fun i => (A i).derivative.coeff j) l
      (𝓝 (P.derivative.coeff j)) := by
    simp only [coeff_derivative]; exact (h.coeff _).mul_const _
  exact (tendsto_finsetSum _ fun j _ => (hh j).mul_const (t^j)).congr'
    (hb.mono fun i hi => (eval_eq_sum_range' (Nat.lt_succ_of_le hi) t).symm)

theorem PolyLimit.comp {β : Type} {m : Filter β} {u : β → α}
    (h : PolyLimit l A P n) (hu : Tendsto u m l) :
    PolyLimit m (fun j => A (u j)) P n :=
  ⟨h.deg,hu.eventually h.bound,fun t => (h.limit t).comp hu⟩

end
end SmalePugh.Proof.Scales
end

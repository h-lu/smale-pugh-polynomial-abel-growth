module

public import SmalePugh.Proof.ClosedMotion
import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.Polynomial.Basic

/-!
# Extension of the homogenized profile and vector field across the two ends
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Kinetics
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Polynomial Real

variable {Q : Polynomial ℝ} {t x D H : ℝ}

def homo (Q : Polynomial ℝ) (t : ℝ) :=
  ∑ i ∈ Q.support, Q.coeff i * t^i * den t^(Q.natDegree-i)

theorem homo_eq (Q : Polynomial ℝ) (ht : t ∈ Ioo (-1:ℝ) 1) :
    homo Q t = Q.eval (line t) * den t^Q.natDegree := by
  rw [homo,eval_eq_sum,Polynomial.sum_def,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have hd := den_pos ht
  rw [line,div_pow,mul_assoc _ (_/_),
    show den t^Q.natDegree = den t^i * den t^(Q.natDegree-i) by
      rw [← pow_add,Nat.add_sub_of_le (le_natDegree_of_mem_supp i hi)],
    ← mul_assoc (_/_),div_mul_cancel₀ _ (pow_pos hd _).ne',mul_assoc]

theorem profile_degree (hp : Profile Q) : 2 ≤ Q.natDegree :=
  (Nat.two_le_iff _).mpr ⟨hp.1.ne',fun h => Nat.not_even_one (h ▸ hp.2.1)⟩

theorem profile_lead (hp : Profile Q) : 0 < Q.leadingCoeff := by
  by_contra! h
  have ht := tendsto_atBot_of_leadingCoeff_nonpos (natDegree_pos_iff_degree_pos.mp hp.1) h
  obtain ⟨v,hv⟩ := (ht.eventually (eventually_lt_atBot 0)).exists
  exact hv.not_ge (hp.2.2 v)

theorem homo_at_end (hp : Profile Q) (ht : t = -1 ∨ t = 1) :
    homo Q t = Q.leadingCoeff := by
  have h₀ : den t = 0 := by rcases ht with rfl|rfl <;> norm_num [den]
  have h₁ : t^Q.natDegree = 1 := by
    rcases ht with rfl|rfl
    · exact hp.2.1.neg_one_pow
    exact one_pow _
  have hn : Q ≠ 0 := leadingCoeff_ne_zero.mp (profile_lead hp).ne'
  rw [homo,Finset.sum_eq_single_of_mem _ (natDegree_mem_support_of_ne_zero hn)]
  · rw [h₁,Nat.sub_self,pow_zero,mul_one,mul_one,coeff_natDegree]
  intro i hi hn
  have hl := le_natDegree_of_mem_supp i hi
  rw [h₀,zero_pow (by omega),mul_zero]

theorem homo_sign (hp : Profile Q) (ht : t ∈ Icc (-1:ℝ) 1) :
    0 ≤ homo Q t ∧ (0 < den t^Q.natDegree ∨ 0 < homo Q t) := by
  rcases (show t = -1 ∨ t = 1 ∨ t ∈ Ioo (-1:ℝ) 1 from by
    simp only [mem_Icc,mem_Ioo] at *; grind) with ht|ht|ht
  · rw [homo_at_end hp (.inl ht)]
    exact ⟨(profile_lead hp).le,.inr (profile_lead hp)⟩
  · rw [homo_at_end hp (.inr ht)]
    exact ⟨(profile_lead hp).le,.inr (profile_lead hp)⟩
  rw [homo_eq Q ht]
  have hd := pow_pos (den_pos ht) Q.natDegree
  exact ⟨mul_nonneg (hp.2.2 _) hd.le,.inl hd⟩

theorem rad_pos (_hd : 0 ≤ D) (_hh : 0 ≤ H) (he : 0 < D ∨ 0 < H) (hx : 0 < x) :
    0 < x*D^2+H^2 := by rcases he with he|he <;> positivity

theorem core_smooth (first : Bool) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d h y : E → ℝ} {w : E} (h₁ : ContDiffAt ℝ 1 d w) (h₂ : ContDiffAt ℝ 1 h w)
    (h₃ : ContDiffAt ℝ 1 y w) (hd : 0 ≤ d w) (hh : 0 ≤ h w)
    (he : 0 < d w ∨ 0 < h w) (hy : 0 < y w) :
    ContDiffAt ℝ 1 (fun z => core first (d z) (h z) (y z)) w := by
  have hN : ContDiffAt ℝ 1 (fun z => nom first (y z)) w := by
    cases first
    · exact h₃
    exact contDiffAt_const
  have hD : ContDiffAt ℝ 1 (fun z => divisor first (d z) (h z) (y z)) w := by
    cases first
    · exact (((h₃.mul (h₁.pow 2)).add (h₂.pow 2)).sqrt (rad_pos hd hh he hy).ne').add h₂
    exact (h₃.mul h₁).add h₂
  exact hN.div hD (divisor_pos first hd hh he hy).ne'

end
end SmalePugh.Proof.Kinetics
end

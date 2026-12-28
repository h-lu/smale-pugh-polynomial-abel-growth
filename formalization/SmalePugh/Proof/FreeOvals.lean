module

public import SmalePugh.Proof.Interpolation
public import SmalePugh.Proof.AreaInjective
public import SmalePugh.Proof.FreeCoefficients
import Mathlib.Tactic.Linarith

/-!
# Prescribing the high variations at ordered levels
-/

set_option autoImplicit false
noncomputable section
open Set Polynomial
namespace SmalePugh.Proof.Lens
open Support Support.Lens
@[expose] public section

variable {α : ℝ} {n : ℕ}

theorem direction_independent (hα : 0 < α) (a : Fin n → ℝ)
    (h : ∑ i, C (a i)*direction α (i.val+1) = 0) : ∀ i, a i = 0 := by
  intro j
  by_contra hj
  let S := Finset.univ.filter (fun i => a i ≠ 0)
  have hn : S.Nonempty := ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  let i := S.max' hn
  have hi : a i ≠ 0 := (Finset.mem_filter.mp (S.max'_mem hn)).2
  have he := congrArg (fun p : Polynomial ℝ => p.coeff (i.val+1)) h
  simp only [finsetSum_coeff,coeff_C_mul,coeff_zero] at he
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)] at he
  · simp only [direction,coeff_sub,coeff_C_mul_X_pow,Nat.add_sub_cancel,
      ite_true,Nat.succ_ne_self,ite_false,sub_zero] at he
    exact (mul_ne_zero hi (by positivity)) he
  intro k _ hk
  by_cases hz : a k = 0
  · rw [hz,zero_mul]
  have hki : k < i := lt_of_le_of_ne
    (Finset.le_max' S k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩)) hk
  simp only [direction,coeff_sub,coeff_C_mul_X_pow,Nat.add_sub_cancel,
    ite_eq_right (show i.val+1 ≠ k.val+1 by omega),
    ite_eq_right (show i.val+1 ≠ k.val by omega),sub_zero,mul_zero]

def change (α : ℝ) (i : Fin n) (b : Ioo 0 (peak α)) :=
  areaTransform α (direction α (i.val+1)) b

theorem change_independent (A : Frame) (n : ℕ) :
    LinearIndependent ℝ (change (n := n) A.α) := by
  obtain ⟨l,hl,he⟩ : ∃ l : ℕ, 1 ≤ l ∧ A.α = (l:ℝ)⁻¹ := by
    have h := A.mode
    rw [Mode] at h
    split at h
    · exact h.2
    exact ⟨1,le_rfl,by simpa using h.1⟩
  rw [Fintype.linearIndependent_iff]
  intro a h
  apply direction_independent A.positive
  have hinj : ∀ F, (∀ b ∈ Ioo 0 (peak A.α), areaTransform A.α F b = 0) → F = 0 := by
    rw [he]; exact areaInjective l hl
  apply hinj
  intro b hb
  rw [area_sum A.positive hb]
  have h' := congrFun h ⟨b,hb⟩
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,change] using h'

theorem freeOvals : FreeOvals := by
  intro p pos r c α M _ hd hm
  let A := Frame.mk p pos α M r c hm hd
  constructor
  · intro a
    obtain ⟨d,hd',hv⟩ := vary_data hd a
    exact ⟨d,hd',hv,fun _ hb => vary_oval hv A.positive hb⟩
  obtain ⟨b,hb,h⟩ := ordered_evaluations (change_independent A (r-1))
  refine ⟨fun i => (b i).val,fun _ _ h' => hb h',fun i => (b i).property,fun y => ?_⟩
  have he (a : Fin (r-1) → ℝ) :
      (∀ i, oval c α (b i) - (∑ j, a j * areaTransform α (direction α (j.val+1)) (b i)) = y i) ↔
      ∀ i, (∑ j, a j * change A.α j (b i)) = oval c α (b i) - y i := by
    apply forall_congr'
    intro i
    dsimp [change,A]
    constructor <;> intro <;> linarith
  simp_rw [he]
  exact h _

end
end SmalePugh.Proof.Lens
end

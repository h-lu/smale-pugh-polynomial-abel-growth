module

public import SmalePugh.Proof.JetRemainder
import Mathlib.Tactic.Linarith

/-!
# Identifying the inverse transport coefficients with the Taylor coefficients
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Inverse
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section


variable {L : Type} [RCLike L]

theorem derivative_truncation {f : L → L} (h : AnalyticAt L f 0)
    {n : ℕ} (a : ℕ → L)
    (he : ∃ R : L → L, AnalyticAt L R 0 ∧ ∀ᶠ z in 𝓝 (0:L),
      f z - ∑ j ∈ Finset.range n, a j*z^j = z^n * R z)
    (j : ℕ) (hj : j < n) : iteratedDeriv j f 0 = a j * j.factorial := by
  let F := fun z : L => ∑ i ∈ Finset.range n, a i*z^i
  have ha : AnalyticAt L F 0 := by
    unfold F
    apply Finset.analyticAt_fun_sum
    exact fun i _ => analyticAt_const.mul (analyticAt_id.pow i)
  obtain ⟨R,hR,he⟩ := he
  have ho : (n:ℕ∞) ≤ analyticOrderAt (fun z => f z - F z) 0 :=
    (natCast_le_analyticOrderAt (h.fun_sub ha)).mpr
      ⟨R,hR,by simpa only [sub_zero,smul_eq_mul] using he⟩
  have hv := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (h.fun_sub ha)).mp ho j hj
  change iteratedDeriv j (f - F) 0 = 0 at hv
  rw [iteratedDeriv_sub h.contDiffAt ha.contDiffAt,sub_eq_zero] at hv
  rw [hv]
  unfold F
  rw [iteratedDeriv_fun_sum (f := fun i z => a i*z^i)
    (fun i _ => contDiffAt_const.mul (contDiffAt_id.pow _))]
  simp_rw [iteratedDeriv_const_mul_field,iteratedDeriv_fun_pow_zero]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj)]
  · simp
  intro i _ hi
  simp [Ne.symm hi]

theorem tay_truncation {f : ℂ → ℂ} (h : AnalyticAt ℂ f 0)
    {n : ℕ} (a : ℕ → ℂ)
    (he : ∃ R : ℂ → ℂ, AnalyticAt ℂ R 0 ∧ ∀ᶠ z in 𝓝 (0:ℂ),
      f z - ∑ j ∈ Finset.range n, a j*z^j = z^n * R z)
    (j : ℕ) (hj : j < n) : tay f 0 j = a j := by
  rw [tay,derivative_truncation h a he j hj,mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]

theorem tay_J (p : Pair) (t : ℝ) (j : ℕ) : tay (J p t) 0 j = (jet p j t : ℂ) :=
  tay_truncation (analytic_J (backward_zero p t)) (n := j+2) (fun i => (jet p i t : ℂ))
    (J_expansion p t j) j (by omega)

theorem tay_I (p : Pair) (j : ℕ) : tay (I p) 0 j = (jet p (j+2) 1 : ℂ) :=
  tay_truncation (analytic_I (backward_zero p 1)) (n := j+1) (fun i => (jet p (i+2) 1 : ℂ))
    (I_expansion p j) j (by omega)

theorem inverseLaw : InverseLaw := by
  intro K
  obtain ⟨ρ,hρ,h⟩ := uniform_shots K
  refine ⟨ρ,hρ,fun p hp hk => ?_⟩
  have hs := h p hp hk
  refine ⟨hs.1,fun t ht => ⟨fun _ hz => analytic_J (hs.2 _ ht _ hz),
    fun _ hz => ⟨hs.2 _ ht _ hz,fun _ hx => left_value hx⟩,tay_J p t⟩,hs.analytic,
    fun _ hz => analytic_unit (hs.forward hz),tay_I p,fun z hz => ?_⟩
  have hf := hs.forward hz
  have hb := hs.reverse hz
  exact ⟨(backward_return hf).1,(backward_return hf).2,unit_ne hf,inverse_unit hf,
    inverse_zero_iff hf hb,inverse_order hf hb⟩

end
end SmalePugh.Proof.Inverse
end

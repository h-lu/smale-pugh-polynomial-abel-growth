module

public import SmalePugh.Proof.LegComponents
import Mathlib.Tactic.FieldSimp

/-!
# Limiting equations on the two legs
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Compress
open Support Support.Flow Support.Lens Support.Compression Support.Planar
@[expose] public section

def offset (p : Pair) (o : Bool) (s : ℝ) := if o then 0 else q p (ideal o s)
def reference (p : Pair) (o : Bool) (s y : ℝ) :=
  if o then 0 else phaseD s * active p (ideal o s) y

variable {σ s y : ℝ} {o : Bool} {m n : ℕ} {p : Pair}

@[fun_prop] theorem q_C1 (p : Pair) : ContDiff ℝ 1 (q p) := by
  have he : deriv (q p) = fun t => p.2.eval t - meanB p := funext fun t => (q_deriv p t).deriv
  exact contDiff_one_iff_deriv.mpr ⟨fun t => (q_deriv p t).differentiableAt,
    he.symm ▸ p.2.continuous.sub continuous_const⟩

@[fun_prop] theorem offset_cont (p : Pair) (o : Bool) : Continuous (offset p o) := by
  unfold offset
  split
  · exact continuous_const
  · exact (q_cont p).comp (ideal_cont _)

theorem offset_ne (h : 0 < σ*(y-offset p o s)) : y-offset p o s ≠ 0 :=
  right_ne_zero_of_mul h.ne'

theorem reference_smooth (h : 0 < σ*(y-offset p o s)) :
    ContDiffAt ℝ 1 (Function.uncurry (reference p o)) (s,y) := by
  have hp : ContDiff ℝ 1 (fun t => p.1.eval t) :=
    contDiff_iff_contDiffAt.mpr fun t => (analytic_poly p.1 t).contDiffAt
  have hn := offset_ne h
  unfold Function.uncurry reference active
  split
  · exact contDiffAt_const
  next ho =>
    rw [offset,ite_eq_right ho] at hn
    fun_prop (disch := exact hn)

namespace Family

def model (P : Family m n p) (τ σ : ℝ) (o : Bool) (w : Stages) :=
  (P.design τ w.1).motion σ o w.2.1 w.2.2
def safe (P : Family m n p) (τ σ : ℝ) (o : Bool) (w : Stages) :=
  (P.design τ w.1).Safe σ o w.2.1 w.2.2

variable (P : Family m n p) (τ : ℝ) {ι : Type} {l : Filter ι} {v : ι → Stages}
  {Y S : ι → ℝ}

theorem motion_limit (hσ : σ ∈ signs) (h : 0 < σ*(y-offset p o s))
    (hv : Tendsto v l stages) (hs : Tendsto S l (𝓝 s)) (hy : Tendsto Y l (𝓝 y)) :
    (∀ᶠ i in l, P.safe τ σ o (v i) (S i) (Y i)) ∧
      Tendsto (fun i => P.model τ σ o (v i) (S i) (Y i)) l (𝓝 (reference p o s y)) := by
  have hd := (limit_δ hv).mono_right nhdsWithin_le_nhds
  have ht := time_limit o hd hs
  have hx := P.X_limit τ hσ o hv ht hy
  have hu : 0 < turnSign o * (σ * (if o then -2*σ else y-q p (ideal o s))) := by
    cases o
    · simpa only [turnSign,Bool.false_eq_true,ite_false,one_mul,offset] using h
    · simp only [turnSign,ite_true,mul_left_comm σ (-2),sign_sq hσ]
      norm_num
  have hr := (root_limit o).comp (height_limit σ hv hy)
  refine ⟨((height_limit σ hv hy).eventually (good_near o)).and
      (((hx.const_mul σ).const_mul (turnSign o)).eventually (lt_mem_nhds hu)),?_⟩
  have hn := right_ne_zero_of_mul (right_ne_zero_of_mul hu.ne')
  have hdk := (show Continuous dk by unfold dk; fun_prop).continuousAt.tendsto.comp ht
  have hy' := P.Y_limit τ hσ o hv ht hy
  have h₁ := ((slope_cont.continuousAt.tendsto.comp hr).div (P.G_limit τ hv ht) one_ne_zero)
  have h₂ := (rate_limit o hd hs).mul hy'
  have h₃ := (((kick_div o hv hs).mul hdk).mul (P.C_limit τ σ o hv ht hy)).mul
    (P.V_limit τ σ o hv ht hy)
  have hh := (h₁.mul (h₂.sub h₃)).div hx hn
  simp only [zero_mul,sub_zero,div_one] at hh
  cases o
  · simp only [Bool.false_eq_true,ite_false,turnSign,pole,slope,zero_pow (by decide : 2 ≠ 0),
      mul_zero,sub_zero,one_mul] at hh
    have hn' : y-q p (ideal false s) ≠ 0 := hn
    have he : phaseD s * (-meanB p*y-(p.1.eval (ideal false s)-meanB p*q p (ideal false s))) /
        (y-q p (ideal false s)) = reference p false s y := by
      simp only [reference,Bool.false_eq_true,ite_false,active]
      field_simp
      ring
    rw [he] at hh
    exact hh
  · simp only [ite_true,mul_zero,zero_div] at hh
    exact hh

end Family
end
end SmalePugh.Proof.Compress
end

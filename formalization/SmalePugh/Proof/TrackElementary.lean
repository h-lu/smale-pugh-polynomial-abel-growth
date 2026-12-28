module

public import SmalePugh.Proof.KernelApproximation
import Mathlib.Tactic.Linarith

/-!
# Transfer of the incoming and outgoing limits across a growing cell
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Kinetics
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Real Scalar Polynomial

variable {first : Bool} {c z : ℝ} {Q : Polynomial ℝ}

theorem rate_anti (first : Bool) {H A : ℝ → ℝ} {t : ℝ} (hc : 0 ≤ A t) (hh : 0 ≤ H t) :
    Antitone (rate first A H t) :=
  fun x _ h => mul_le_mul_of_nonneg_left
    (quo_anti first (exp_pos x) (exp_le_exp.mpr h) hh) hc

theorem log_track (first : Bool) (hc : 0 < c) (hp : Profile Q) (hz : 0 < z) :
    ∃ Y : ℝ → ℝ, Tendsto Y atBot (𝓝 (log z)) ∧ Tendsto Y atTop (𝓝 (log (step first (c,Q) z))) ∧
      ∀ t, Y t ∈ Icc (log z) (log (step first (c,Q) z)) ∧
        HasDerivAt Y (rate first (fun _ => c) Q.eval t (Y t)) t := by
  obtain ⟨Y,hy,hy',hd⟩ := elementary_log (a := (c,Q)) first hc hp hz
  have hm : Monotone Y := monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt) fun t => by
    rw [(hd t).deriv]
    exact (mul_pos hc (quo_pos first (exp_pos _) (hp.2.2 _))).le
  exact ⟨Y,hy,hy',fun t => ⟨⟨hm.le_of_tendsto hy _,hm.ge_of_tendsto hy' _⟩,hd t⟩⟩

theorem trace_of_global {f : RHS} {Y : ℝ → ℝ} (h : ∀ t, HasDerivAt Y (f t (Y t)) t)
    (a b : ℝ) : Trace f a b Y :=
  ⟨rfl,fun t _ => (h t).continuousAt.continuousWithinAt,fun t _ => (h t).hasDerivWithinAt⟩

variable {ι : Type} {l : Filter ι} {a b : ι → ℝ} {H X : ι → ℝ → ℝ}

theorem cell_limit (first : Bool) (hc : 0 < c) (hp : Profile Q) (hz : 0 < z)
    (ha : Tendsto a l atBot) (hb : Tendsto b l atTop)
    (hu : LocalLimit l H Q.eval) {ρ : ℝ} (hρ : 0 < ρ)
    (hlo : ∀ᶠ i in l, ∀ t ∈ Icc (a i) (b i), ρ * Q.eval t ≤ H i t)
    (hX : ∀ᶠ i in l, Trace (rate first (fun _ => c) (H i)) (a i) (b i) (X i))
    (hx : Tendsto (fun i => X i (a i)) l (𝓝 (log z))) :
    Tendsto (fun i => X i (b i)) l (𝓝 (log (step first (c,Q) z))) := by
  have hab : ∀ᶠ i in l, a i ≤ b i :=
    ((ha.eventually (eventually_le_atBot 0)).and (hb.eventually (eventually_ge_atTop 0))).mono
      (fun _ h => h.1.trans h.2)
  obtain ⟨Y,hy,hy',hd⟩ := log_track first hc hp hz
  have hY (i : ι) := trace_of_global (f := rate first (fun _ => c) Q.eval)
    (fun t => (hd t).2) (a i) (b i)
  refine tracking_limit (Y := fun _ => Y) hab
    (track (U := fun i => rate first (fun _ => c) (H i)) (V := fun _ => rate first (fun _ => c) Q.eval)
      (profile_defect first hp hc hu hρ hlo (log z) (log (step first (c,Q) z))) ?_ hx (hy.comp ha))
    (hy'.comp hb)
  filter_upwards [hX,hlo] with i hi ki
  exact ⟨hi,hY i,fun t ht => .inl ⟨(hd t).1,rate_anti first hc.le
    ((mul_nonneg hρ.le (hp.2.2 _)).trans (ki t ht))⟩⟩

end
end SmalePugh.Proof.Kinetics
end

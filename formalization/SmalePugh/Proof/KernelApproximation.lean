module

public import SmalePugh.Proof.KernelDecay
import Mathlib.Tactic.Linarith

/-!
# Approximation on growing intervals by a single elementary velocity
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Kinetics
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Real Scalar Polynomial

def rate (first : Bool) (c H : ℝ → ℝ) (s x : ℝ) := c s * quotient first (exp x) (H s)

def LocalLimit {ι : Type} (l : Filter ι) (f : ι → ℝ → ℝ) (g : ℝ → ℝ) :=
  ∀ t : ℝ, Tendsto (fun p : ι × ℝ => f p.1 p.2) (l ×ˢ 𝓝 t) (𝓝 (g t))

variable {ι : Type} {l : Filter ι} {r s c : ℝ} {Q : Polynomial ℝ} {a b : ι → ℝ}
  {H A : ι → ℝ → ℝ} {first : Bool}

theorem local_rate (hp : Profile Q) (hu : LocalLimit l H Q.eval)
    (hc : LocalLimit l A (fun _ => c)) (r s R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ t : ℝ, |t| ≤ R → ∀ x ∈ Icc r s,
    |rate first (A i) (H i) t x - rate first (fun _ => c) Q.eval t x| < ε := by
  let P (i : ι) (z : ℝ × ℝ) :=
    |rate first (A i) (H i) z.1 z.2 - rate first (fun _ => c) Q.eval z.1 z.2| < ε
  have ht : ∀ᶠ i in l, ∀ z ∈ Icc (-R) R ×ˢ Icc r s, P i z := by
    apply filter_uniform (isCompact_Icc.prod isCompact_Icc)
    intro z _
    let L := l ×ˢ 𝓝 z
    have h₁ : Tendsto (fun u : ι × ℝ × ℝ => u.2.1) L (𝓝 z.1) :=
      continuous_fst.continuousAt.tendsto.comp tendsto_snd
    have h₂ : Tendsto (fun u : ι × ℝ × ℝ => u.2.2) L (𝓝 z.2) :=
      continuous_snd.continuousAt.tendsto.comp tendsto_snd
    have hb : Tendsto (fun u : ι × ℝ × ℝ => (u.1,u.2.1)) L (l ×ˢ 𝓝 z.1) :=
      tendsto_fst.prodMk h₁
    have h₃ := quotient_limit first h₂ ((hu z.1).comp hb) (hp.2.2 _)
    have h₄ := quotient_limit first h₂ ((Q.continuous.tendsto _).comp h₁) (hp.2.2 _)
    have he := ((((hc z.1).comp hb).mul h₃).sub (h₄.const_mul c)).abs
    rw [sub_self,abs_zero] at he
    exact he.eventually (gt_mem_nhds hε)
  exact ht.mono fun i hi t ht x hx => hi (t,x) ⟨abs_le.mp ht,hx⟩

theorem profile_defect (first : Bool) (hp : Profile Q) (hc : 0 < c)
    (hu : LocalLimit l H Q.eval) {ρ : ℝ} (hρ : 0 < ρ)
    (hlo : ∀ᶠ i in l, ∀ t ∈ Icc (a i) (b i), ρ * Q.eval t ≤ H i t)
    (r s : ℝ) :
    SmallDefect l a b (Icc r s) (fun i t x =>
      rate first (fun _ => c) (H i) t x - rate first (fun _ => c) Q.eval t x) := by
  obtain ⟨δ,T,hd,_,hg⟩ := profile_tail hp
  have hr := ratio_pos r
  apply small_defect_of_decay (T := T)
    (show 0 < c*(ratioBound r/(ρ*δ)) + c*(ratioBound r/δ) by positivity)
  · intro R ε hε
    exact (local_rate (first := first) (A := fun _ _ => c) hp hu
      (fun _ => tendsto_const_nhds) r s R hε).mono (fun i hi t _ => hi t)
  filter_upwards [hlo] with i hi t ht he x hx
  have hk := hp.2.2 t
  have hh := (mul_nonneg hρ.le hk).trans (hi t ht)
  have hk' : ρ*δ*t^2 ≤ H i t :=
    by rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left (hg t he) hρ.le).trans (hi t ht)
  simp only [rate]
  apply (mul_le_mul_of_nonneg_right (abs_sub _ _) (sq_nonneg t)).trans
  rw [abs_of_pos (mul_pos hc (quo_pos first (exp_pos x) hh)),
    abs_of_pos (mul_pos hc (quo_pos first (exp_pos x) hk)),add_mul,mul_assoc,mul_assoc c]
  exact add_le_add (mul_le_mul_of_nonneg_left (quotient_decay (mul_pos hρ hd) hh hk' hx.1) hc.le)
    (mul_le_mul_of_nonneg_left (quotient_decay hd hk (hg _ he) hx.1) hc.le)

end
end SmalePugh.Proof.Kinetics
end

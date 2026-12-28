module

public import SmalePugh.Proof.RealClock
public import SmalePugh.Proof.ArcFunctions
import Mathlib.Tactic.Linarith

/-!
# Whole-line trajectories from a compact time interval, with endpoint limits
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Kinetics
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Real Polynomial

def ClosedMotion (first : Bool) (c : ℝ) (Q : ℝ → ℝ) (z y : ℝ) : Prop :=
  ∃ X : ℝ → ℝ, X (-1) = z ∧ X 1 = y ∧ ContinuousOn X (Icc (-1) 1) ∧
    ∀ t ∈ Ioo (-1:ℝ) 1,
      0 < X t ∧ HasDerivAt X (c * (jac t * kernel first (X t) (Q (line t)))) t

variable {first : Bool} {c y z : ℝ} {Q : Polynomial ℝ}

theorem ClosedMotion.elementary (h : ClosedMotion first c Q.eval z y) :
    Elementary first (c,Q) z y := by
  obtain ⟨X,hx,hy,hc,hd⟩ := h
  have he {l : Filter ℝ} {x : ℝ} (hm : x ∈ Icc (-1:ℝ) 1) (ht : Tendsto clock l (𝓝 x)) :
      Tendsto (X ∘ clock) l (𝓝 (X x)) := (hc x hm).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall fun v => Ioo_subset_Icc_self (clock_mem v)⟩)
  refine ⟨X ∘ clock,by rw [← hx]; exact he (by simp) clock_bot,
    by rw [← hy]; exact he (by simp) clock_top,fun v => ⟨(hd _ (clock_mem v)).1,?_⟩⟩
  have hh := (hd _ (clock_mem v)).2.comp v (clock_deriv v)
  rw [line_clock,mul_right_comm,mul_assoc c,inv_mul_cancel_left₀ (jac_pos (clock_mem v)).ne'] at hh
  exact hh

def divisor (first : Bool) (D H x : ℝ) :=
  if first then x*D+H else √(x*D^2 + H^2) + H

def nom (first : Bool) (x : ℝ) := if first then 1 else x

def core (first : Bool) (D H x : ℝ) :=
  nom first x / divisor first D H x

theorem divisor_pos (first : Bool) {D H x : ℝ} (hd : 0 ≤ D) (hh : 0 ≤ H)
    (he : 0 < D ∨ 0 < H) (hx : 0 < x) : 0 < divisor first D H x := by
  cases first <;> simp only [divisor,Bool.false_eq_true,ite_false,ite_true] <;>
    rcases he with he|he <;> positivity

theorem core_scale (first : Bool) {D : ℝ} (hD : 0 < D) (x h : ℝ) (hx : 0 < x) :
    D * core first D (h*D) x = kernel first x h := by
  cases first
  · have hs : √(x*D^2+(h*D)^2) = √(x+h^2)*D := by
      rw [mul_pow,← add_mul,sqrt_mul (by positivity),sqrt_sq hD.le]
    simp only [kernel_two hx,core,divisor,nom,Bool.false_eq_true,ite_false,hs,
      ← add_mul,← mul_div_assoc]
    rw [mul_comm D x,mul_div_mul_right _ _ hD.ne']
  simp only [core,divisor,nom,kernel,ite_true,← add_mul]
  rw [one_div,mul_inv,← mul_assoc,mul_right_comm,mul_inv_cancel₀ hD.ne',one_mul]

def density (q : ℕ) (t : ℝ) := (1+t^2)*(den t)^(q-2)

def compactRHS (first : Bool) (q : ℕ) (H : ℝ → ℝ) (t x : ℝ) :=
  density q t * core first (den t^q) (H t) x

theorem compactRHS_eq {q : ℕ} (hq : 2 ≤ q) {Q H : ℝ → ℝ} {t x : ℝ}
    (ht : t ∈ Ioo (-1:ℝ) 1) (he : H t = Q (line t)*den t^q) (hx : 0 < x) :
    compactRHS first q H t x = jac t * kernel first x (Q (line t)) := by
  have hd := den_pos ht
  rw [compactRHS,he,← core_scale first (pow_pos hd q) x _ hx,← mul_assoc]
  congr 1
  rw [density,jac,div_mul_eq_mul_div,eq_div_iff (by positivity),
    mul_assoc,← pow_add,Nat.sub_add_cancel hq]

end
end SmalePugh.Proof.Kinetics
end

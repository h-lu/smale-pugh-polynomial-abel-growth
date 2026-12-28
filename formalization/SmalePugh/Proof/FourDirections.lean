module

public import SmalePugh.Proof.ScaledTaylor
import Mathlib.Tactic.Linarith

/-!
# Successive analytic differences along the four transverse coordinates
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Weight
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Cub Inverse Polynomial
open scoped ContDiff


def insert4 (x : Adapt) (g v a b : ℝ) : Adapt :=
  ![x 0,x 1,x 2,x 3,g,v,a,b]

theorem insert4_self (x : Adapt) : insert4 x (x 4) (x 5) (x 6) (x 7) = x := by
  funext i; fin_cases i <;> rfl

theorem pencil_eq (x : Adapt) (g : ℝ) :
    (insert4 x g 0 0 0).pair = pencil x.Q (x 3) g := by
  change fromPQ (C (x 3)*x.Q + C g*L + C 0*U) x.Q 0 0 = _
  simp [pencil]

def lineG (y : Adapt × ℝ) := I (insert4 y.1 y.2 0 0 0).pair
def dG (x : Adapt) := paramDiff lineG (x,x 4)

theorem lineG_family (p : Adapt × ℝ) : HolomorphicFamily lineG p 0 :=
  (adapt_family _).comp (q := p) (u := fun y => insert4 y.1 y.2 0 0 0)
    (by
      apply ContDiffAt.analyticAt
      rw [contDiffAt_pi]
      intro i; fin_cases i <;> simp [insert4] <;> fun_prop)

theorem dG_family (x : Adapt) : HolomorphicFamily dG x 0 :=
  (holomorphic_paramDiff (lineG_family _) (lineG_family _)).comp
    (q := x) (u := fun y => (y,y 4)) (by apply ContDiffAt.analyticAt; fun_prop)

def lineV (y : Adapt × ℝ) := I (insert4 y.1 (y.1 4) y.2 0 0).pair
def dV (x : Adapt) := paramDiff lineV (x,x 5)

theorem lineV_family (p : Adapt × ℝ) : HolomorphicFamily lineV p 0 :=
  (adapt_family _).comp (q := p) (u := fun y => insert4 y.1 (y.1 4) y.2 0 0)
    (by
      apply ContDiffAt.analyticAt
      rw [contDiffAt_pi]
      intro i; fin_cases i <;> simp [insert4] <;> fun_prop)

theorem dV_family (x : Adapt) : HolomorphicFamily dV x 0 :=
  (holomorphic_paramDiff (lineV_family _) (lineV_family _)).comp
    (q := x) (u := fun y => (y,y 5)) (by apply ContDiffAt.analyticAt; fun_prop)

def lineA (y : Adapt × ℝ) := I (insert4 y.1 (y.1 4) (y.1 5) y.2 0).pair
def dA (x : Adapt) := paramDiff lineA (x,x 6)

theorem lineA_family (p : Adapt × ℝ) : HolomorphicFamily lineA p 0 :=
  (adapt_family _).comp (q := p) (u := fun y => insert4 y.1 (y.1 4) (y.1 5) y.2 0)
    (by
      apply ContDiffAt.analyticAt
      rw [contDiffAt_pi]
      intro i; fin_cases i <;> simp [insert4] <;> fun_prop)

theorem dA_family (x : Adapt) : HolomorphicFamily dA x 0 :=
  (holomorphic_paramDiff (lineA_family _) (lineA_family _)).comp
    (q := x) (u := fun y => (y,y 6)) (by apply ContDiffAt.analyticAt; fun_prop)

def lineB (y : Adapt × ℝ) := I (insert4 y.1 (y.1 4) (y.1 5) (y.1 6) y.2).pair
def dB (x : Adapt) := paramDiff lineB (x,x 7)

theorem lineB_family (p : Adapt × ℝ) : HolomorphicFamily lineB p 0 :=
  (adapt_family _).comp (q := p) (u := fun y => insert4 y.1 (y.1 4) (y.1 5) (y.1 6) y.2)
    (by
      apply ContDiffAt.analyticAt
      rw [contDiffAt_pi]
      intro i; fin_cases i <;> simp [insert4] <;> fun_prop)

theorem dB_family (x : Adapt) : HolomorphicFamily dB x 0 :=
  (holomorphic_paramDiff (lineB_family _) (lineB_family _)).comp
    (q := x) (u := fun y => (y,y 7)) (by apply ContDiffAt.analyticAt; fun_prop)

theorem separate (x : Adapt) :
    ∀ᶠ y : Adapt × ℂ in 𝓝 (x,0),
      I y.1.pair y.2 = y.1 7*dB y.1 y.2 + y.1 6*dA y.1 y.2 +
        y.1 5*dV y.1 y.2 + y.1 4*dG y.1 y.2 := by
  have hc := center_family (F := fun y : Adapt => (insert4 y 0 0 0 0).pair)
    ((lineG_family (x,0)).comp (u := fun y => (y,0)) (analyticAt_id.prod analyticAt_const))
    (fun y => by rw [pencil_eq]; exact pencil_center _ _ (primitive_ends _ _ _))
  filter_upwards [hc] with ⟨u,z⟩ hu
  dsimp only at *
  simp only [dB,dA,dV,dG,paramDiff_spec,lineB,lineA,lineV,lineG,insert4_self,hu,
    sub_add_sub_cancel,sub_zero,sub_add_cancel]

theorem param_tay (f : Adapt × ℝ → ℂ → ℂ)
    (hf : ∀ y, HolomorphicFamily f y 0) (x : Adapt) (j : ℕ)
    (c : ℝ → ℂ) (hc : Continuous c)
    (he : ∀ t : ℝ, tay (f (x,t)) 0 j - tay (f (x,0)) 0 j = t*c t)
    (s : ℝ) : tay (paramDiff f (x,s)) 0 j = c s := by
  have hd (t : ℝ) := holomorphic_paramDiff (hf (x,t)) (hf (x,0))
  refine extend_nonzero (f := fun t => tay (paramDiff f (x,t)) 0 j)
    (continuous_iff_continuousAt.mpr fun t =>
      ((hd t).taylor j).continuousAt.comp (f := fun t => (x,t)) (by fun_prop)) hc ?_ s
  intro t ht
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr ht)
  rw [← tay_mul (hd t).slice,← he]
  simp_rw [paramDiff_spec]
  rw [tay,tay,tay,iteratedDeriv_fun_sub (hf _).slice.contDiffAt (hf _).slice.contDiffAt,sub_div]

end
end SmalePugh.Proof.Weight
end

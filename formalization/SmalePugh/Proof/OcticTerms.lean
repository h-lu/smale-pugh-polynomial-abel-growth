module

public import SmalePugh.Proof.BranchInverse
import Mathlib.Tactic.Linarith

/-!
# Analytic scaled coefficients of the inverse in degrees three through seven
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Weight
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Cub Inverse Polynomial
open scoped ContDiff


def correction (j : ℕ) (x : Adapt) := tay (ddG x) 0 j

theorem smooth_correction (j : ℕ) : ContDiff ℝ ω (correction j) :=
  contDiff_iff_contDiffAt.mpr fun x => ((ddG_family x).taylor j).contDiffAt

abbrev Data := Adapt × ℝ × Weights

structure Aligned (x : Adapt) (d : ℝ) (v : Weights) : Prop where
  m2 : moment x 2 = d^4*v 2
  m3 : moment x 3 = d^2*v 1
  u : x 3 = d*v 0
  g : x 4 = d^5*v 3
  v5 : x 5 = x 4*d^6*v 4
  a : x 6 = x 4*d^7*v 5
  b : x 7 = x 4*d^8*v 6

variable {x : Adapt} {d : ℝ} {v : Weights}

def K3 (x : Adapt) (_d : ℝ) (v : Weights) : ℂ :=
  (v 0:ℂ)*v 2 + N (x 0)*v 3

theorem smooth_K3 : ContDiff ℝ ω (fun t : Data => K3 t.1 t.2.1 t.2.2) := by
  unfold K3 N
  have hr : ContDiff ℝ ω Complex.ofReal := Complex.ofRealCLM.contDiff
  fun_prop

theorem Aligned.k3 (h : Aligned x d v) :
    tay (dG x) 0 3 = (d:ℂ)^5*K3 x d v := by
  rw [tayG3,← show moment x 2 = m 2 (x 0) (x 1) (x 2) from rfl,h.m2,h.u,h.g,K3]
  push_cast
  ring

def K4 (x : Adapt) (d : ℝ) (v : Weights) : ℂ :=
  (v 2:ℂ)/2+(v 0:ℂ)^2*v 1 + (d:ℂ)*v 3*correction 4 x

theorem smooth_K4 : ContDiff ℝ ω (fun t : Data => K4 t.1 t.2.1 t.2.2) := by
  unfold K4
  have hc := smooth_correction 4
  have hr : ContDiff ℝ ω Complex.ofReal := Complex.ofRealCLM.contDiff
  fun_prop

theorem Aligned.k4 (h : Aligned x d v) :
    tay (dG x) 0 4 = (d:ℂ)^4*K4 x d v := by
  have hv := variation_end6 (x 3) (show Moments.ends (-1) x.Q from primitive_ends _ _ _)
  rw [tayG,show 4+2 = 6 from rfl,hv]
  simp only [show ∀ j, part x.Q j 1 = moment x j from fun _ => rfl,h.m2,h.m3,h.u,h.g,K4,correction]
  push_cast
  ring

def K5 (x : Adapt) (d : ℝ) (v : Weights) : ℂ :=
  4*(v 0:ℂ)*v 1/3+(v 0:ℂ)^3*moment x 4 + (d:ℂ)^2*v 3*correction 5 x

theorem smooth_K5 : ContDiff ℝ ω (fun t : Data => K5 t.1 t.2.1 t.2.2) := by
  unfold K5
  have hc := smooth_correction 5
  have hm4 : ContDiff ℝ ω (fun x => moment x 4) := smooth_moment _
  have hr : ContDiff ℝ ω Complex.ofReal := Complex.ofRealCLM.contDiff
  fun_prop

theorem Aligned.k5 (h : Aligned x d v) :
    tay (dG x) 0 5 = (d:ℂ)^3*K5 x d v := by
  have hv := variation_end7 (x 3) (show Moments.ends (-1) x.Q from primitive_ends _ _ _)
  rw [tayG,show 5+2 = 7 from rfl,hv]
  simp only [show ∀ j, part x.Q j 1 = moment x j from fun _ => rfl,h.m3,h.u,h.g,K5,correction]
  push_cast
  ring

def K6 (x : Adapt) (d : ℝ) (v : Weights) : ℂ :=
  (v 1:ℂ)/2+29*(v 0:ℂ)^2*moment x 4/12 + (d:ℂ)^2*(v 0:ℂ)^4*moment x 5 +
    (d:ℂ)^3*v 3*correction 6 x

theorem smooth_K6 : ContDiff ℝ ω (fun t : Data => K6 t.1 t.2.1 t.2.2) := by
  unfold K6
  have hc := smooth_correction 6
  have hm4 : ContDiff ℝ ω (fun x => moment x 4) := smooth_moment _
  have hm5 : ContDiff ℝ ω (fun x => moment x 5) := smooth_moment _
  have hr : ContDiff ℝ ω Complex.ofReal := Complex.ofRealCLM.contDiff
  fun_prop

theorem Aligned.k6 (h : Aligned x d v) :
    tay (dG x) 0 6 = (d:ℂ)^2*K6 x d v := by
  have hv := variation_end8 (x 3) (show Moments.ends (-1) x.Q from primitive_ends _ _ _)
  rw [tayG,show 6+2 = 8 from rfl,hv]
  simp only [show ∀ j, part x.Q j 1 = moment x j from fun _ => rfl,h.m3,h.u,h.g,K6,correction]
  push_cast
  ring

def K7 (x : Adapt) (d : ℝ) (v : Weights) : ℂ :=
  25*(v 0:ℂ)*moment x 4/12+37*(d:ℂ)^2*(v 0:ℂ)^3*moment x 5/10 +
    (d:ℂ)^4*(v 0:ℂ)^5*moment x 6+(d:ℂ)^4*v 3*correction 7 x

theorem smooth_K7 : ContDiff ℝ ω (fun t : Data => K7 t.1 t.2.1 t.2.2) := by
  unfold K7
  have hc := smooth_correction 7
  have hm4 : ContDiff ℝ ω (fun x => moment x 4) := smooth_moment _
  have hm5 : ContDiff ℝ ω (fun x => moment x 5) := smooth_moment _
  have hm6 : ContDiff ℝ ω (fun x => moment x 6) := smooth_moment _
  have hr : ContDiff ℝ ω Complex.ofReal := Complex.ofRealCLM.contDiff
  fun_prop

theorem Aligned.k7 (h : Aligned x d v) :
    tay (dG x) 0 7 = (d:ℂ)^1*K7 x d v := by
  have hv := variation_end9 (x 3) (show Moments.ends (-1) x.Q from primitive_ends _ _ _)
  rw [tayG,show 7+2 = 9 from rfl,hv]
  simp only [show ∀ j, part x.Q j 1 = moment x j from fun _ => rfl,h.u,h.g,K7,correction]
  push_cast
  ring

theorem tayG8 {q σ : ℝ} (hσ : σ ∈ signs) :
    tay (dG (extremePoint q σ)) 0 8 = (5:ℂ)*E q σ/8 := by
  rw [dG_response]
  change (response (primitive q (σ*q/7) 0) 0 0 10 1:ℂ) = _
  simp [variation_end10 0 (primitive_ends _ _ _),part_m,m4_extreme _ _ hσ]

end
end SmalePugh.Proof.Weight
end

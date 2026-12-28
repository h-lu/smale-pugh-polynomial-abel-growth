module

public import SmalePugh.Proof.OcticTerms
import Mathlib.Tactic.Linarith

/-!
# Holomorphic factor on the aligned coordinates
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Weight
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Cub Inverse Polynomial
open scoped ContDiff


def factor (t : Data) (z : ℂ) :=
  let x := t.1
  let d := t.2.1
  let v := t.2.2
  (v 6:ℂ)*layer dB 0 (x,d) z + v 5*layer dA 1 (x,d) z +
    v 4*layer dV 2 (x,d) z + K3 x d v*z^3 + K4 x d v*z^4 +
    K5 x d v*z^5 + K6 x d v*z^6 + K7 x d v*z^7 + layer dG 8 (x,d) z

theorem factor_family (x : Adapt) (v : Weights) (z : ℂ) :
    HolomorphicFamily factor (x,0,v) z := by
  let p : Data := (x,0,v)
  have hu : AnalyticAt ℝ (fun t : Data => (t.1,t.2.1)) p :=
    analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)
  have hl {f : Adapt → ℂ → ℂ} (h : HolomorphicFamily f x 0) (j : ℕ) :
      HolomorphicFamily (fun t : Data => layer f j (t.1,t.2.1)) p z :=
    (layer_family h j z).comp (q := p) (u := fun t : Data => (t.1,t.2.1)) hu
  have hm (i : Fin 7) : AnalyticAt ℝ (fun t : Data => t.2.2 i) p := by
    apply ContDiffAt.analyticAt; fun_prop
  have hc {k : Data → ℂ} (h : ContDiff ℝ ω k) (i : ℕ) :
      HolomorphicFamily (fun t w => k t*w^i) p z :=
    (HolomorphicFamily.constant h.contDiffAt.analyticAt z).mul
      ((HolomorphicFamily.state p z).pow i)
  have h₀ := ((hl (dB_family x) 0).real_mul (hm 6)).add
    ((hl (dA_family x) 1).real_mul (hm 5))
  have h₁ := h₀.add ((hl (dV_family x) 2).real_mul (hm 4))
  have h₂ := h₁.add (hc smooth_K3 3)
  have h₃ := h₂.add (hc smooth_K4 4)
  have h₄ := h₃.add (hc smooth_K5 5)
  have h₅ := h₄.add (hc smooth_K6 6)
  have h₆ := h₅.add (hc smooth_K7 7)
  exact h₆.add (hl (dG_family x) 8)

variable {x : Adapt} {d : ℝ} {v : Weights}

theorem Aligned.gterm (h : Aligned x d v) (z : ℂ) :
    dG x (d*z) = (d:ℂ)^8*(K3 x d v*z^3 + K4 x d v*z^4 +
      K5 x d v*z^5 + K6 x d v*z^6 + K7 x d v*z^7 + layer dG 8 (x,d) z) := by
  change layer dG 0 (x,d) z = _
  have hs := layer_step (dG_family x)
  rw [hs 0,hs 1,hs 2,hs 3,hs 4,hs 5,hs 6,hs 7,tayG0,tayG1,tayG2,h.k3,h.k4,h.k5,h.k6,h.k7]
  ring

theorem Aligned.factor_eq (h : Aligned x d v) (z : ℂ)
    (hsep : I x.pair (d*z) = x 7*dB x (d*z) + x 6*dA x (d*z) +
      x 5*dV x (d*z) + x 4*dG x (d*z)) :
    I x.pair (d*z) = ((d^5*v 3*d^8:ℝ):ℂ)*factor (x,d,v) z := by
  have ha : dA x (d*z) = d*layer dA 1 (x,d) z := by
    simpa only [tayA0,zero_mul,zero_add] using! layer_step (dA_family x) 0 z d
  have hv : dV x (d*z) = (d:ℂ)^2*layer dV 2 (x,d) z := by
    change layer dV 0 (x,d) z = _
    rw [layer_step (dV_family x) 0,layer_step (dV_family x) 1,tayV0,tayV1]
    ring
  rw [hsep,ha,hv,h.gterm,h.b,h.a,h.v5,h.g]
  dsimp only [factor]
  rw [show dB x (d*z) = layer dB 0 (x,d) z from rfl]
  push_cast
  ring

theorem factor_zero {q σ : ℝ} (hσ : σ ∈ signs) (v : Weights) (z : ℂ) :
    factor (extremePoint q σ,0,v) z = evalC (phi q σ v) z := by
  have hm : moment (extremePoint q σ) 4 = E q σ := m4_extreme _ _ hσ
  dsimp only [factor]
  rw [layer_zero (dB_family _),layer_zero (dA_family _),layer_zero (dV_family _),
    layer_zero (dG_family _),tayB0,tayA1,tayV2,tayG8 hσ]
  simp [K3,K4,K5,K6,K7,hm,show extremePoint q σ 0 = q from rfl,evalC,phi,eval₂_add,
    eval₂_mul,eval₂_pow]
  ring

end
end SmalePugh.Proof.Weight
end

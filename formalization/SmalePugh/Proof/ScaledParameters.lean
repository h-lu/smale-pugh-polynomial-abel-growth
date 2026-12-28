module

public import SmalePugh.Proof.OcticFactor
import Mathlib.Tactic.Linarith

/-!
# Scaled chart parameters on neighborhoods of both extreme branches
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Weight
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Cub Inverse Polynomial
open scoped ContDiff


abbrev Parameters := ℝ × ℝ × Weights

def toMom (y : Parameters) : Triple := (y.1,y.2.1^2*y.2.2 1,y.2.1^4*y.2.2 2)
def coords (f : Triple → ℝ) (y : Parameters) : Adapt := scaledAt f y.1 y.2.1 y.2.2
def expand (f : Triple → ℝ) (y : Parameters) := factor (coords f y,y.2)

variable {q σ : ℝ} {f : Triple → ℝ}

theorem toMom_zero (q : ℝ) (v : Weights) : toMom (q,0,v) = (q,0,0) := by simp [toMom]

theorem analytic_coords (hq : q ≠ 0) (hf : LocalInverse q σ f) (v : Weights) :
    AnalyticAt ℝ (coords f) (q,0,v) := by
  have hm : ContDiffAt ℝ ω (fun y : Parameters => f (toMom y)) (q,0,v) := by
    apply ContDiffAt.comp (f := toMom) (g := f) _ _ (by unfold toMom; fun_prop)
    rw [toMom_zero]; exact hf.1.contDiffAt
  apply ContDiffAt.analyticAt
  rw [contDiffAt_pi]
  intro i
  fin_cases i <;> simp [coords,scaledAt,scaled]
  all_goals first | exact hm | unfold N; fun_prop (disch := dsimp; positivity) | fun_prop

theorem aligned_coords (hq : q ≠ 0) (hf : LocalInverse q σ f) (v : Weights) :
    ∀ᶠ y in 𝓝 ((q,0,v) : Parameters), Aligned (coords f y) y.2.1 y.2.2 := by
  have ht : Tendsto toMom (𝓝 ((q,0,v) : Parameters)) (𝓝 (q,0,0)) := by
    rw [← toMom_zero q v]
    exact (show Continuous toMom by unfold toMom; fun_prop).tendsto _
  filter_upwards [ht.eventually hf.2.2.1,continuous_fst.continuousAt.eventually_ne hq]
    with ⟨u,d,w⟩ hm hu
  refine ⟨?_,hm,rfl,rfl,rfl,rfl,rfl⟩
  change m 2 u (f (u,d^2*w 1,d^4*w 2)) (d^4*w 2/N u) = _
  rw [d_moment,mul_div_cancel₀ _ (N_ne hu)]

theorem coords_zero {r : ℝ} (hr : f (r,0,0) = σ*r/7) (v : Weights) :
    coords f (r,0,v) = extremePoint r σ := by
  simp [coords,scaledAt,scaled,hr,extremePoint]

theorem branch_zero (hf : LocalInverse q σ f) (hσ : σ ∈ signs) :
    ∀ᶠ r in 𝓝 q, f (r,0,0) = σ*r/7 := by
  have ht : Continuous (fun r : ℝ => (r,σ*r/7,(0:ℝ))) := by fun_prop
  filter_upwards [(ht.tendsto q).eventually hf.2.2.2] with r hr
  have hσ₂ : σ^2 = 1 := by rcases (show σ = 1 ∨ σ = -1 from hσ) with rfl|rfl <;> norm_num
  have h₃ : m 3 r (σ*r/7) 0 = 0 := by rw [m3_zero,div_pow,mul_pow,hσ₂]; ring
  simpa only [d_moment,mul_zero,h₃] using hr

theorem expand_family (hq : q ≠ 0) (hf : LocalInverse q σ f) (v : Weights) (z : ℂ) :
    HolomorphicFamily (expand f) (q,0,v) z :=
  (factor_family (coords f (q,0,v)) v z).comp (q := (q,0,v))
    (u := fun y => (coords f y,y.2)) ((analytic_coords hq hf v).prod analyticAt_snd)

theorem expand_zero (hf : LocalInverse q σ f) (hσ : σ ∈ signs) (v : Weights) :
    expand f (q,0,v) = evalC (phi q σ v) := by
  funext z
  rw [expand,coords_zero hf.2.1]
  exact factor_zero hσ v z

end
end SmalePugh.Proof.Weight
end

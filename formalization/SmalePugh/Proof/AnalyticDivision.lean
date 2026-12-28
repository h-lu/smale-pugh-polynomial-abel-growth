module

public import SmalePugh.Proof.SecantIdentity
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith

/-!
# The jointly analytic divided difference at a possibly vanishing parameter
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Secant
@[expose] public section

open scoped NNReal ENNReal
variable {K E F : Type} [NontriviallyNormedField K]
  [NormedAddCommGroup E] [NormedSpace K E] [NormedAddCommGroup F] [NormedSpace K F]
  {n : ℕ}

variable {f : E × K → F} {x : E} {s : K}

def diff (f : E × K → F) (z : E × K) := dslope (fun t => f (z.1,t)) 0 z.2

omit [NormedAddCommGroup E] [NormedSpace K E] in
theorem diff_spec (f : E × K → F) (y : E × K) : y.2 • diff f y = f y - f (y.1,0) := by
  simpa only [sub_zero] using! sub_smul_dslope (fun t => f (y.1,t)) 0 y.2

omit [NormedAddCommGroup E] [NormedSpace K E] in
theorem diff_nonzero (f : E × K → F) (x : E) (hs : s ≠ 0) :
    diff f (x,s) = s⁻¹ • (f (x,s) - f (x,0)) := by
  rw [← diff_spec f (x,s)]
  exact (inv_smul_smul₀ hs _).symm

variable [CompleteSpace F]

theorem analytic_diff_zero (h : AnalyticAt K f (x,0)) :
    AnalyticAt K (diff f) (x,0) := by
  obtain ⟨g,hg,he⟩ := factor_at_zero h
  apply hg.congr
  filter_upwards [hg.eventually_analyticAt,he.eventually_nhds] with ⟨y,t⟩ hy ht
  by_cases hn : t = 0
  · subst t
    have hd := (hasDerivAt_id' (0:K)).smul hy.curry_right.differentiableAt.hasDerivAt
    have hd' : HasDerivAt (fun s => f (y,s)) (g (y,0)) 0 := by
      have hd'' : HasDerivAt (fun s => s • g (y,s)) (g (y,0)) (0:K) := by
        simpa using! hd
      apply (hd''.add_const (f (y,0))).congr_of_eventuallyEq
      filter_upwards [((continuous_const.prodMk continuous_id).tendsto (0:K)).eventually ht] with s hs
      exact sub_eq_iff_eq_add.mp hs
    exact (dslope_same (fun s => f (y,s)) 0 |>.trans hd'.deriv).symm
  rw [diff_nonzero f y hn,ht.self_of_nhds]
  exact (inv_smul_smul₀ hn _).symm

theorem analytic_diff (hf : AnalyticAt K f (x,s)) (h : AnalyticAt K f (x,0)) :
    AnalyticAt K (diff f) (x,s) := by
  by_cases hs : s = 0
  · subst s
    exact analytic_diff_zero h
  have h₀ : AnalyticAt K (fun z : E × K => f (z.1,0)) (x,s) :=
    h.comp (f := fun z : E × K => (z.1,0)) (analyticAt_fst.prod analyticAt_const)
  have hd : AnalyticAt K (fun z : E × K => z.2⁻¹ • (f z - f (z.1,0))) (x,s) :=
    (analyticAt_snd.inv hs).smul (hf.sub h₀)
  apply hd.congr
  filter_upwards [continuous_snd.continuousAt.eventually_ne hs] with z hz
  exact (diff_nonzero f z.1 hz).symm

end
end SmalePugh.Proof.Secant
end

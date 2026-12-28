module

public import SmalePugh.Proof.UniformDiscs
import Mathlib.Tactic.Linarith

/-!
# Removable parameter differences preserving holomorphy of all state slices
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section


variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f : P × ℝ → ℂ → ℂ} {p : P} {s : ℝ} {z : ℂ}

def paramDiff (f : P × ℝ → ℂ → ℂ) (x : P × ℝ) (z : ℂ) :=
  dslope (fun t => f (x.1,t) z) 0 x.2

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem paramDiff_spec (f : P × ℝ → ℂ → ℂ) (p : P) (s : ℝ) (z : ℂ) :
    (s : ℂ)*paramDiff f (p,s) z = f (p,s) z - f (p,0) z := by
  simpa only [sub_zero,Complex.real_smul] using! sub_smul_dslope (fun t => f (p,t) z) 0 s

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem paramDiff_value (f : P × ℝ → ℂ → ℂ) (p : P) (s : ℝ) (z : ℂ) :
    paramDiff f (p,s) z = divide (fun t => f (p,t) z - f (p,0) z) s := by
  by_cases hs : s = 0
  · subst s
    simp [paramDiff,divide,deriv_sub_const]
  rw [divide,ite_eq_right hs,eq_div_iff (Complex.ofReal_ne_zero.mpr hs),mul_comm,paramDiff_spec]

theorem joint_paramDiff (h : HolomorphicFamily f (p,s) z) (h₀ : HolomorphicFamily f (p,0) z) :
    AnalyticAt ℝ (Function.uncurry (paramDiff f)) ((p,s),z) := by
  let F := fun x : (P × ℂ) × ℝ => f (x.1.1,x.2) x.1.2
  have ha (t : ℝ) (ht : HolomorphicFamily f (p,t) z) :
      AnalyticAt ℝ F ((p,z),t) :=
    ht.joint.comp (f := fun x : (P × ℂ) × ℝ => ((x.1.1,x.2),x.1.2)) (x := ((p,z),t))
      (((analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd).prod
        (analyticAt_snd.comp analyticAt_fst))
  have he := Secant.analytic_diff (ha s h) (ha 0 h₀)
  exact he.comp (f := fun x : (P × ℝ) × ℂ => ((x.1.1,x.2),x.1.2)) (x := ((p,s),z))
    (((analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd).prod
      (analyticAt_snd.comp analyticAt_fst))

theorem holomorphic_paramDiff (h : HolomorphicFamily f (p,s) z)
    (h₀ : HolomorphicFamily f (p,0) z) : HolomorphicFamily (paramDiff f) (p,s) z := by
  have he : ∀ᶠ y : (P × ℝ) × ℂ in 𝓝 ((p,s),z),
      HolomorphicFamily f y.1 y.2 ∧ HolomorphicFamily f (y.1.1,0) y.2 :=
    h.near.and ((((continuous_fst.comp continuous_fst).prodMk continuous_const).prodMk
      continuous_snd).tendsto ((p,s),z) |>.eventually h₀.near)
  refine ⟨joint_paramDiff h h₀,?_⟩
  filter_upwards [he.eventually_nhds] with ⟨⟨x,u⟩,w⟩ hw
  apply analytic_limit (f := fun t => paramDiff f (x,t)) u
  have hm : Continuous (fun y : ℝ × ℂ => ((x,y.1),y.2)) := by fun_prop
  filter_upwards [(hm.tendsto (u,w)).eventually hw] with ⟨t,v⟩ ht
  refine ⟨(joint_paramDiff ht.1 ht.2).continuousAt.comp (x := (t,v))
    (f := fun y : ℝ × ℂ => ((x,y.1),y.2)) hm.continuousAt,fun hn => ?_⟩
  have hd : AnalyticAt ℂ (fun w => (f (x,t) w - f (x,0) w)/(t:ℂ)) v :=
    (ht.1.slice.sub ht.2.slice).div analyticAt_const (Complex.ofReal_ne_zero.mpr hn)
  apply hd.congr
  exact Eventually.of_forall fun z => by
    rw [paramDiff_value,divide,ite_eq_right (show t ≠ 0 from hn)]

end
end SmalePugh.Proof
end

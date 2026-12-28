module

public import SmalePugh.Proof.MatchCoordinates
import Mathlib.Tactic.Linarith

/-!
# Disappearance of the matching equation at a center
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Match
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open scoped unitInterval ContDiff
open Polynomial


variable {k y : ℝ}

theorem regular_shots (hk : k^2 = 2) (hy : 0 < y) :
    ∀ᶠ z in 𝓝 (base,y), 0 < z.2 ∧ k/z.2 ∈ realDomain (pair z.1) := by
  have hs : ((base,k/y),(1:ℝ)) ∈ Segment.domain (abelFamily (d := 3)) Prod.snd (-1) :=
    full_base hk hy
  have ht : ContinuousAt (fun z : Data => ((z.1,k/z.2),(1:ℝ))) (base,y) :=
    (continuousAt_fst.prodMk (continuousAt_const.div continuousAt_snd hy.ne')).prodMk
      continuousAt_const
  exact (continuousAt_snd.eventually (lt_mem_nhds hy)).and
    (ht.eventually (eventually_mem_set.mpr (Segment.analytic (abel_chart ℝ 3 (-1)) hs).1))

namespace Shots

variable (S : Shots k)

theorem center_positive (hy : 0 < y) :
    ∀ᶠ z in 𝓝 (base,y), Center (pair z.1) (-1) → S.value z = 0 := by
  filter_upwards [regular_shots S.hk hy] with ⟨q,t⟩ hz hc
  have he : k/t ∈ closed (pair q) (-1) := (center_iff_eq.mp hc).symm ▸ hz.2
  simpa only [div_div_cancel₀ S.ne] using S.zero he (by rw [div_div_cancel₀ S.ne]; exact hz.1)

theorem center (hy : 0 ≤ y) :
    ∀ᶠ z in 𝓝 (base,y), Center (pair z.1) (-1) → S.value z = 0 := by
  rcases hy.eq_or_lt with e|e
  · subst y
    obtain ⟨U,hU,V,hV,h⟩ := mem_nhds_prod_iff.mp (S.analytic le_rfl).eventually_analyticAt
    obtain ⟨r,hr,hrV⟩ := Metric.mem_nhds_iff.mp hV
    let t := r/2
    have ht : 0 < t := half_pos hr
    have ht' : t ∈ Metric.ball (0:ℝ) r := by
      rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos ht]
      exact half_lt_self hr
    obtain ⟨U',hU',V',hV',h'⟩ := mem_nhds_prod_iff.mp (S.center_positive ht)
    filter_upwards [prod_mem_nhds (inter_mem hU hU') (Metric.ball_mem_nhds _ hr)]
      with ⟨q,y⟩ hz hc
    have ha : AnalyticOnNhd ℝ (fun x => S.value (q,x)) (Metric.ball (0:ℝ) r) :=
      fun x hx => (show AnalyticAt ℝ S.value (q,x) from
        h (show (q,x) ∈ U ×ˢ V from ⟨hz.1.1,hrV hx⟩)).curry_right
    have he : (fun x => S.value (q,x)) =ᶠ[𝓝 t] 0 := by
      filter_upwards [hV'] with x hx using h' (show (q,x) ∈ U' ×ˢ V' from ⟨hz.1.2,hx⟩) hc
    exact ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_ball _ _).isPreconnected ht' he hz.2
  exact S.center_positive e

def along (z : Point × ℝ) := S.value (coords z.1,z.2)
def lineValue (z : (Axis × ℝ) × ℝ) := S.along ((z.1.1,z.2),z.1.2)
def divided (p : Point) (y : ℝ) := k * Secant.diff S.lineValue ((p.1,y),p.2)

theorem along_analytic (v : Dir) (hy : 0 ≤ y) : AnalyticAt ℝ S.along (pin v,y) := by
  have h : AnalyticAt ℝ S.value (coords (pin v),y) := by rw [coords_pin]; exact S.analytic hy
  exact h.comp (x := (pin v,y)) (f := fun z : Point × ℝ => (coords z.1,z.2))
    ((coords_smooth.contDiffAt.analyticAt.comp analyticAt_fst).prod analyticAt_snd)

theorem divided_analytic (v : Dir) (hy : 0 ≤ y) :
    AnalyticAt ℝ (Function.uncurry S.divided) (pin v,y) := by
  have h : AnalyticAt ℝ S.lineValue (((origin,v),y),0) :=
    (S.along_analytic v hy).comp (f := fun z : (Axis × ℝ) × ℝ => ((z.1.1,z.2),z.1.2))
      (x := (((origin,v),y),0))
      (((analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd).prod
        (analyticAt_snd.comp analyticAt_fst))
  exact analyticAt_const.mul ((Secant.analytic_diff_zero h).comp
    (x := (pin v,y)) (f := fun z : Point × ℝ => ((z.1.1,z.2),z.1.2))
    (((analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd).prod
      (analyticAt_snd.comp analyticAt_fst)))

theorem divided_eq (v : Dir) (hy : 0 ≤ y) :
    ∀ᶠ z in 𝓝 (pin v,y), z.1.2 * S.divided z.1 z.2 = k * S.along z := by
  have ht : Tendsto (fun z : Point × ℝ => (coords (z.1.1,0),z.2)) (𝓝 (pin v,y)) (𝓝 (base,y)) := by
    have h : Continuous (fun z : Point × ℝ => (coords (z.1.1,0),z.2)) := by
      have hc := coords_smooth.continuous
      fun_prop
    simpa only [show coords ((pin v).1,0) = base from coords_pin v] using h.tendsto (pin v,y)
  filter_upwards [ht.eventually (S.center hy)] with ⟨⟨u,d⟩,x⟩ hc
  have he := Secant.diff_spec S.lineValue ((u,x),d)
  change d * Secant.diff S.lineValue ((u,x),d) = S.along ((u,d),x) - S.value (coords (u,0),x) at he
  rw [show S.value (coords (u,0),x) = 0 from hc (coords_center _),sub_zero] at he
  simp only [divided]
  rw [mul_left_comm,he]

end Shots

end
end SmalePugh.Proof.Match
end

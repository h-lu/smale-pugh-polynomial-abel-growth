module

public import SmalePugh.Proof.AnalyticDivision
public import SmalePugh.Proof.Shooting
import Mathlib.Tactic.Linarith

/-!
# Multiplicity transfer at every nonzero closed solution
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Match
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open scoped unitInterval ContDiff
open Polynomial


variable {k s : ℝ} {q : Cubics}

theorem difference_order {F G : ℝ → ℝ} {p : Pair}
    (hr : s ∈ closed p (-1)) (hn : s ≠ 0) (ha : AnalyticAt ℝ F s)
    (he : ∀ᶠ t in 𝓝 s, G t = F t - F (ret p (-1) t)) :
    analyticOrderAt (D p) s ≤ analyticOrderAt G s := by
  let f (z : ℝ × ℝ) := F z.1 - F (z.1+z.2)
  have hf : AnalyticAt ℝ f (s,0) := by
    have hl : AnalyticAt ℝ F (s+0) := by simpa
    exact (ha.comp analyticAt_fst).sub (hl.comp (x := (s,(0:ℝ))) (f := fun z : ℝ × ℝ => z.1+z.2) (analyticAt_fst.add analyticAt_snd))
  let u (t : ℝ) := displacement p (-1) t
  have hu : AnalyticAt ℝ u s := (analytic_ret hr.1).sub analyticAt_id
  have h₀ : u s = 0 := sub_eq_zero.mpr hr.2
  let v (t : ℝ) := Secant.diff f (t,u t)
  have hv : AnalyticAt ℝ v s := by
    have h : AnalyticAt ℝ (Secant.diff f) (s,u s) := by rw [h₀]; exact Secant.analytic_diff_zero hf
    exact h.comp (f := fun t => (t,u t)) (analyticAt_id.prod hu)
  have he' : G =ᶠ[𝓝 s] u * v := by
    filter_upwards [he] with t ht
    have h := Secant.diff_spec f (t,u t)
    rw [ht]
    exact (by simpa [smul_eq_mul,f,v,u,displacement] using h.symm)
  have he'' : analyticOrderAt u s = analyticOrderAt (D p) s := by
    rw [show u = displacement p (-1) from rfl,displacement_order hr.1,ite_eq_right hn,zero_add]; rfl
  rw [analyticOrderAt_congr he',analyticOrderAt_mul hu hv,he'']
  exact le_self_add

def rightShot (q : Cubics) (s : ℝ) :=
  Segment.endValue (abelFamily (d := 3)) Prod.snd 1 ((q,s),(0:ℝ))

theorem rightShot_eq {x : ℝ → ℝ} (h : Solves (pair q) 1 0 s x) : rightShot q s = x 0 :=
  Segment.determined (abel_chart ℝ 3 1).2.1 (p := (q,s)) h

theorem rightShot_middle (hs : s ∈ realDomain (pair q)) :
    Solves (pair q) 1 0 (ret (pair q) (-1) s) (path (pair q) (-1) s) := by
  apply follows_mono (F := velocity (pair q)) (reverse_solves (path_solves hs))
  rw [uIcc_comm]
  exact Icc_subset_uIcc (by constructor <;> norm_num)

theorem rightShot_chart {x : ℝ → ℝ} (h : Solves (pair q) 1 0 s x) :
    AnalyticAt ℝ (rightShot q) s ∧
      ∀ᶠ t in 𝓝 s, ∃ v, Solves (pair q) 1 0 t v := by
  have he := Segment.analytic (abel_chart ℝ 3 1) (z := ((q,s),(0:ℝ))) ⟨x,h⟩
  exact ⟨analytic_initial (d := 3) (v := q) h,
    ((tendsto_const_nhds.prodMk_nhds tendsto_id).prodMk_nhds tendsto_const_nhds).eventually
      (eventually_mem_set.mpr he.1)⟩

theorem Shots.order (S : Shots k) (hs : s ∈ closed (pair q) (-1)) (hy : 0 < k/s) :
    analyticOrderAt (D (pair q)) s ≤ analyticOrderAt (fun y => S.value (q,y)) (k/s) := by
  have hn : s ≠ 0 := by intro h; simp [h] at hy
  have hu : AnalyticAt ℝ (fun t => k/t) s := analyticAt_const.div analyticAt_id hn
  have hu' : deriv (fun t => k/t) s ≠ 0 := by
    rw [((hasDerivAt_const s k).fun_div (hasDerivAt_id' s) hn).deriv]
    simpa using div_ne_zero (neg_ne_zero.mpr S.ne) (pow_ne_zero 2 hn)
  rw [← analyticOrderAt_comp_of_deriv_ne_zero hu hu']
  have hr := rightShot_middle (q := q) hs.1
  rw [hs.2] at hr
  have hneq : rightShot q s ≠ 0 := by
    rw [rightShot_eq hr]
    exact right_ne_zero_of_mul (solves_sign hr hn right_mem_uIcc).ne'
  obtain ⟨ha,hv⟩ := rightShot_chart hr
  apply difference_order hs hn ((square_analytic k hneq).comp ha)
  filter_upwards [hu.continuousAt.eventually (lt_mem_nhds hy),hv,
      (return_open (pair q) (-1)).eventually_mem hs.1] with t ht hw hd
  obtain ⟨x,hx⟩ := hw
  have hR := S.right.agrees (q,k/t) ht x (by
    change Solves _ _ _ (k/(k/t)) _
    rwa [div_div_cancel₀ S.ne])
  simp only [Function.comp_apply,value,hR,S.from_left hd ht,rightShot_eq hx,
    rightShot_eq (rightShot_middle hd)]

end
end SmalePugh.Proof.Match
end

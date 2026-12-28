module

public import SmalePugh.Proof.SecantSeries
import Mathlib.Tactic.Linarith

/-!
# Analytic division with simultaneous parameters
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

theorem term_identity (p : FormalMultilinearSeries K (E × K) F) (i : Fin (n+1)) (x : E × K) :
    x.2 • term p i (fun _ => x) =
      p (n+1) (fun j => if j < i then x else if i = j then x - (x.1,0) else (x.1,0)) := by
  rw [term,ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ← smul_apply,← map_smul,ContinuousMultilinearMap.curryMid_apply]
  congr 1
  funext j
  by_cases h : j = i
  · subst j
    cases x; simp [Prod.smul_mk,Prod.mk_sub_mk]
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq h
  rw [Fin.insertNth_apply_succAbove,ite_eq_right (Ne.symm h)]
  simp only [select]
  split <;> rfl

theorem series_identity (p : FormalMultilinearSeries K (E × K) F) (n : ℕ) (x : E × K) :
    x.2 • series p n (fun _ => x) =
      p (n+1) (fun _ => x) - p (n+1) (fun _ => (x.1,0)) := by
  have h := (p (n+1)).toMultilinearMap.map_sub_map_piecewise
    (fun _ => x) (fun _ => (x.1,0)) Finset.univ
  simp only [Finset.piecewise_univ,Finset.mem_univ,true_implies] at h
  rw [series,sum_apply,Finset.smul_sum]
  simp_rw [term_identity]
  exact h.symm

variable [CompleteSpace F] {x : E} {f : E × K → F}

theorem factor_at_zero (h : AnalyticAt K f (x,0)) :
    ∃ g : E × K → F, AnalyticAt K g (x,0) ∧
      ∀ᶠ y in 𝓝 (x,(0:K)), f y - f (y.1,0) = y.2 • g y := by
  obtain ⟨p,hp⟩ := h
  let q := series p
  have hq := q.hasFPowerSeriesOnBall (positive_radius hp.radius_pos)
  have ha : AnalyticAt K q.sum ((x,0)-(x,0)) := by rw [sub_self]; exact hq.analyticAt
  have ht : Tendsto (fun y : E × K => y-(x,0)) (𝓝 (x,0)) (𝓝 0) :=
    by rw [← sub_self (x,(0:K))]; exact (continuous_id.sub continuous_const).tendsto _
  have ht' : Tendsto (fun y : E × K => (y.1,(0:K))) (𝓝 (x,0)) (𝓝 (x,0)) :=
    (continuous_fst.tendsto _).prodMk_nhds tendsto_const_nhds
  refine ⟨fun y => q.sum (y-(x,0)),ha.comp (f := fun y => y-(x,0))
    (analyticAt_id.sub analyticAt_const),?_⟩
  filter_upwards [hp.eventually_hasSum_sub,ht'.eventually hp.eventually_hasSum_sub,
    ht.eventually hq.hasFPowerSeriesAt.eventually_hasSum] with y h₁ h₂ h₃
  have hs := (hasSum_nat_add_iff' 1).mpr (h₁.sub h₂)
  have hz : p 0 (fun _ => y-(x,0)) = p 0 (fun _ => (y.1,0)-(x,0)) := by
    congr 1; funext j; exact Fin.elim0 j
  simp only [Finset.sum_range_one,hz,sub_self,sub_zero] at hs
  rw [zero_add] at h₃
  refine hs.unique ((h₃.const_smul y.2).congr_fun (fun n => ?_))
  obtain ⟨a,b⟩ := y
  simpa only [Prod.mk_sub_mk,sub_self,sub_zero] using!
    (series_identity p n (a-x,b)).symm

end
end SmalePugh.Proof.Secant
end

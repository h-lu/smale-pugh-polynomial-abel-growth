module

public import SmalePugh.Proof.PoleClock
import Mathlib.Tactic.Linarith

/-!
# Analytic Abel shooting from a varying initial time
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Match
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open scoped unitInterval ContDiff
open Polynomial


def segmentTime (b : ℝ) := tau * Curve.const (0-b) + Curve.const b

theorem segmentTime_analytic (b : ℝ) : AnalyticAt ℝ segmentTime b := by
  have hc := (Curve.const (E := ℝ)).analyticAt
  exact (analyticAt_const.mul ((hc _).comp (analyticAt_const.sub analyticAt_id))).add (hc _)

def movingField (z : Data × Curve ℝ) :=
  (0-z.1.2) • (applyC z.1.1.1 (segmentTime z.1.2) * z.2^3 +
    applyC z.1.1.2 (segmentTime z.1.2) * z.2^2)

theorem movingField_analytic (z : Data × Curve ℝ) : AnalyticAt ℝ movingField z := by
  have ht : AnalyticAt ℝ (fun w : Data × Curve ℝ => w.1.2) z :=
    analyticAt_snd.comp analyticAt_fst
  have hf : AnalyticAt ℝ (fun w : Data × Curve ℝ => w.1.1) z :=
    analyticAt_fst.comp analyticAt_fst
  have hs := (segmentTime_analytic _).comp ht
  exact (analyticAt_const.sub ht).smul
    (((poly_substitute (analyticAt_fst.comp hf) hs).mul (analyticAt_snd.pow _)).add
      ((poly_substitute (analyticAt_snd.comp hf) hs).mul (analyticAt_snd.pow _)))

theorem moving_eval (z : Data) (x : Curve ℝ) (t : I) :
    movingField (z,x) t = unitRHS (velocity (pair z.1)) z.2 0 t (x t) := by
  simp only [movingField,ContinuousMap.smul_apply,ContinuousMap.add_apply,
    ContinuousMap.mul_apply,ContinuousMap.pow_apply,applyC_eval]
  rfl

theorem moving_shot {q : Cubics} {r b : ℝ} {x : ℝ → ℝ} (hx : Solves (pair q) b 0 r x) :
    ∃ M : Data → ℝ, AnalyticAt ℝ M (q,b) ∧
      ∀ᶠ z in 𝓝 (q,b), ∃ v, Solves (pair z.1) z.2 0 r v ∧ M z = v 0 := by
  have hy := to_unit (F := velocity (pair q)) hx
  have hc : ContinuousOn (x ∘ stretch b 0) I := by
    simpa only [uIcc_of_le (zero_le_one (α := ℝ))] using hy.2.1
  let y := Curve.restrict hc
  obtain ⟨u,hu,_,hv⟩ := Curve.solve (movingField_analytic ((q,b),y)) (analyticAt_const (v := r))
    (fun v w t ht => by rw [moving_eval,moving_eval,ht])
    (Curve.eq_integral hy (moving_eval _ _) (fun _ => rfl))
  refine ⟨fun z => u z 1,((ContinuousMap.evalCLM ℝ (M := ℝ) (1:I)).analyticAt _).comp hu,?_⟩
  filter_upwards [hv] with z hz
  obtain ⟨v,hv',he⟩ := from_unit
    (Curve.out_solution (F := unitRHS (velocity (pair z.1)) z.2 0) hz (moving_eval z (u z)))
  exact ⟨v,hv',((Curve.out_mem _ (right_mem_Icc.mpr zero_le_one)).symm.trans he.symm)⟩

theorem tail_shot {p : Pair} {r a b : ℝ} {x : ℝ → ℝ} (hx : Solves p a 0 r x)
    (hb : b ∈ uIcc a 0) : Solves p b 0 (x b) x :=
  ⟨rfl,hx.2.1.mono (uIcc_subset_uIcc_right hb),fun t ht =>
    (hx.2.2 t (uIcc_subset_uIcc_right hb ht)).mono (uIcc_subset_uIcc_right hb)⟩

end
end SmalePugh.Proof.Match
end

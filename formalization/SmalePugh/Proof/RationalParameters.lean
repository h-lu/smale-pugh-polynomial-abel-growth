module

public import SmalePugh.Proof.RationalColumns
import Mathlib.Tactic.Linarith

/-!
# Exact recovery at positive scale and rational selection in the parameter neighborhood
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Weight
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Cub Inverse Polynomial
open scoped ContDiff


def decode (d : ℝ) (x : Adapt) : Parameters :=
  (x 0,d,trim (fun i => raw x 0 i / d^exps i))

theorem decode_cont {x : Adapt} (d : ℝ) (hg : x 4 ≠ 0) :
    ContinuousAt (decode d) x := by
  apply ContinuousAt.prodMk (continuous_apply _).continuousAt
  apply ContinuousAt.prodMk continuousAt_const
  rw [continuousAt_pi]
  have h₃ := (smooth_moment 3).continuous.continuousAt (x := x)
  have h₂ := (smooth_moment 2).continuous.continuousAt (x := x)
  intro i
  change ContinuousAt (fun y => raw y 0 i.castSucc / d ^ exps i.castSucc) x
  apply ContinuousAt.div_const
  fin_cases i <;> simp [raw] <;> first
    | exact (continuous_apply _).continuousAt
    | exact h₂
    | exact h₃
    | exact (continuous_apply _).continuousAt.div (continuous_apply _).continuousAt hg

theorem decode_aligned {d : ℝ} {x : Adapt} {v : Weights}
    (ha : Aligned x d v) (hd : 0 < d) (hg : x 4 ≠ 0) :
    decode d x = (x 0,d,v) := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext i
  change raw x 0 i.castSucc / d ^ exps i.castSucc = v i
  rw [div_eq_iff (pow_ne_zero _ hd.ne'),mul_comm]
  fin_cases i
  · change x 3 = d^1*v 0; rw [pow_one,ha.u]
  · exact ha.m3
  · exact ha.m2
  · exact ha.g
  · change x 5/x 4 = d^6*v 4
    rw [ha.v5,mul_assoc,mul_div_cancel_left₀ _ hg]
  · change x 6/x 4 = d^7*v 5
    rw [ha.a,mul_assoc,mul_div_cancel_left₀ _ hg]
  change x 7/x 4 = d^8*v 6
  rw [ha.b,mul_assoc,mul_div_cancel_left₀ _ hg]

theorem recover_near {f : Triple → ℝ} (hf : LocalInverse 1 1 f) :
    ∀ᶠ x in 𝓝 origin, x 0 ≠ 0 ∧
      f (x 0,moment x 3,moment x 2) = x 1 := by
  have hc : Continuous (fun x : Adapt => (x 0,x 1,x 2)) := by fun_prop
  exact ((continuous_apply (0:Fin 8)).continuousAt.eventually_ne (x := origin)
    (show origin 0 ≠ 0 from one_ne_zero)).and ((hc.tendsto origin).eventually hf.2.2.2)

theorem select_rational {f : Triple → ℝ} (hf : LocalInverse 1 1 f)
    {v : Weights} (hv : v 3 ≠ 0) (b : Prop) (hb : b → v 6 = 0)
    {P : Parameters → Prop} (hP : ∀ᶠ y in 𝓝 ((1,0,v) : Parameters), P y) :
    ∃ y : Parameters, P y ∧ 0 < y.2.1 ∧ RationalCubics (coords f y).pair ∧
      (b → coords f y 7 = 0) := by
  have ht : Tendsto (fun d : ℝ => ((1,d,v) : Parameters)) (𝓝[>] 0) (𝓝 (1,0,v)) :=
    tendsto_const_nhds.prodMk_nhds ((tendsto_nhds_of_tendsto_nhdsWithin tendsto_id).prodMk_nhds
      tendsto_const_nhds)
  have hl := (analytic_coords one_ne_zero hf v).continuousAt.tendsto.comp ht
  rw [coords_zero hf.2.1] at hl
  obtain ⟨d,hd,he,h₁,h₂⟩ := (eventually_mem_nhdsWithin.and ((ht.eventually
    hP.eventually_nhds).and ((ht.eventually (aligned_coords one_ne_zero hf v)).and
    (hl.eventually (recover_near hf).eventually_nhds)))).exists
  let x := coords f (1,d,v)
  have hd' : 0 < d := hd
  have hg : x 4 ≠ 0 := mul_ne_zero (pow_ne_zero _ hd'.ne') hv
  have hdec : decode d x = (1,d,v) := decode_aligned h₁ hd' hg
  have h₃ : ∀ᶠ a in 𝓝 x, P (decode d a) ∧ coords f (decode d a) = a := by
    have hu := (decode_cont d hg).tendsto
    rw [hdec] at hu
    filter_upwards [hu.eventually he,h₂,
      (continuous_apply (4:Fin 8)).continuousAt.eventually_ne hg] with a hp ha hn
    exact ⟨hp,(recovery (t := fun i => raw a 0 i / d^exps i) (z := 0)
      ha.1 hn hd' ha.2 (fun _ => rfl)).1⟩
  obtain ⟨a,⟨hp,he'⟩,hr,hb'⟩ := approx_adapt (show x 0 ≠ 0 from one_ne_zero) h₃ b
    (fun h => (h₁.b.trans (by simp [hb h])))
  exact ⟨decode d a,hp,hd',by rwa [he'],by rwa [he']⟩

end
end SmalePugh.Proof.Weight
end

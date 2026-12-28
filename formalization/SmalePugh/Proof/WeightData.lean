module

public import SmalePugh.Proof.ExtremeSequence
import Mathlib.Tactic.Linarith

/-!
# Recovery of all eight adapted coordinates and the scaled real point
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Weight
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Cub Inverse Polynomial
open scoped ContDiff


def raw (x : Adapt) (r : ℝ) : Tuple :=
  ![x 3,moment x 3,moment x 2,x 4,x 5/x 4,x 6/x 4,x 7/x 4,r]

def trim (t : Tuple) : Weights := fun i => t i.castSucc

theorem trim_continuous : Continuous trim :=
  continuous_pi fun _ => continuous_apply _

theorem trim_zero {t : Tuple} (ht : trim t = 0) (ht' : t 7 = 0) : t = 0 := by
  funext i
  fin_cases i
  exacts [congrFun ht 0,congrFun ht 1,congrFun ht 2,congrFun ht 3,
    congrFun ht 4,congrFun ht 5,congrFun ht 6,ht']

variable {a : ℕ → Adapt} {r : ℕ → ℝ} {q σ : ℝ}

theorem raw_limit (ha : ExtremeSeq a q σ) (hr : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n => raw (a n) (r n)) atTop (𝓝 0) := by
  have hm (i : ℕ) : Tendsto (fun n => moment (a n) i) atTop
      (𝓝 (moment (extremePoint q σ) i)) :=
    ((analytic_moment _ i).continuousAt.tendsto.comp ha.limit)
  have h₃ := hm 3
  have h₂ := hm 2
  have hs : σ^2 = 1 := by rcases (show σ = 1 ∨ σ = -1 from ha.sign) with rfl|rfl <;> norm_num
  rw [show moment (extremePoint q σ) 3 = 0 by
    change m 3 q (σ*q/7) 0 = _; rw [m3_zero,div_pow,mul_pow,hs]; ring] at h₃
  rw [show moment (extremePoint q σ) 2 = 0 by
    change m 2 q (σ*q/7) 0 = _; rw [d_moment,mul_zero]] at h₂
  apply tendsto_pi_nhds.mpr
  intro i
  fin_cases i
  exacts [tendsto_pi_nhds.mp ha.limit 3,h₃,h₂,tendsto_pi_nhds.mp ha.limit 4,
    ha.small 5 le_rfl,ha.small 6 (by decide),ha.small 7 (by decide),hr]

theorem recovery {x : Adapt} {d z : ℝ} {t : Tuple} {f : Triple → ℝ}
    (hn : x 0 ≠ 0) (hg : x 4 ≠ 0) (hd : 0 < d)
    (hw : f (x 0,moment x 3,moment x 2) = x 1)
    (ht : ∀ i, t i = raw x z i/d^exps i) :
    coords f (x 0,d,trim t) = x ∧ d*t 7 = z ∧ trim t 3 ≠ 0 := by
  have h (i : Fin 8) : d^exps i*t i = raw x z i := by
    rw [ht,mul_div_cancel₀ _ (pow_ne_zero _ hd.ne')]
  have hu : d*trim t 0 = x 3 := by simpa only [show exps 0 = 1 from rfl,pow_one] using! h 0
  have h₃ : d^2*trim t 1 = moment x 3 := h 1
  have h₂ : d^4*trim t 2 = moment x 2 := h 2
  have he : d^5*trim t 3 = x 4 := h 3
  have h₅ : x 4*d^6*trim t 4 = x 5 := by
    rw [mul_assoc,show d^6*trim t 4 = x 5/x 4 from h 4,mul_div_cancel₀ _ hg]
  have h₆ : x 4*d^7*trim t 5 = x 6 := by
    rw [mul_assoc,show d^7*trim t 5 = x 6/x 4 from h 5,mul_div_cancel₀ _ hg]
  have h₇ : x 4*d^8*trim t 6 = x 7 := by
    rw [mul_assoc,show d^8*trim t 6 = x 7/x 4 from h 6,mul_div_cancel₀ _ hg]
  have hm : moment x 2/N (x 0) = x 2 := by
    rw [moment,d_moment,mul_div_cancel_left₀ _ (N_ne hn)]
  refine ⟨?_,?_,fun ht' => hg (by rw [← he,ht',mul_zero])⟩
  · simp only [coords,scaledAt,scaled,h₃,h₂,hw,hu,he,h₅,h₆,h₇,hm]
    exact insert4_self x
  simpa only [show exps 7 = 1 from rfl,pow_one] using! h 7

theorem can_recover {f : Triple → ℝ} (hf : LocalInverse q σ f) (ha : ExtremeSeq a q σ) :
    ∀ᶠ n in atTop, a n 0 ≠ 0 ∧ a n 4 ≠ 0 ∧
      f (a n 0,moment (a n) 3,moment (a n) 2) = a n 1 := by
  have hc : Continuous (fun x : Adapt => (x 0,x 1,x 2)) := by fun_prop
  have ht := (hc.tendsto _).comp ha.limit
  exact ((tendsto_pi_nhds.mp ha.limit 0).eventually (eventually_ne_nhds ha.ne)).and
    (ha.gamma.and (ht.eventually hf.2.2.2))

end
end SmalePugh.Proof.Weight
end

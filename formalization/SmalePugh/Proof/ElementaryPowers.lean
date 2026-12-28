module

public import SmalePugh.Proof.ElementaryModel
import Mathlib.Tactic.Linarith

/-!
# Normalized second-order elementary powers and the consequent short forward pairs
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Kinetics
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Fusion Polynomial

theorem elementary_powers : ElementaryPowers := by
  intro first j q hq he hj hl
  obtain ⟨R⟩ := response_exists hq he hl first
  let c := (R.coeff (0,0))⁻¹
  have hp := R.coeff_pos hq he hj
  have hc : 0 < c := inv_pos.mpr hp
  refine ⟨c,hc,leading_iff.mpr fun z hz => ?_⟩
  have hu := R.models hz hq he hj hl hc (le_refl 0)
  have hv := R.models hz hq he hj hl hc zero_le_one
  simp only [Q,zero_mul,one_mul,map_zero,add_zero] at hu hv
  have hm : AnalyticAt ℝ R.coeff (param first j q c 1 (0,z)) := by
    rw [param_base]
    exact R.analytic_coeff
  refine ⟨_,_,hu,hv,fun w => w.2^(1+exponent first j q) *
    (c * R.coeff (param first j q c 1 w)),(analytic_rpow hz _).mul
      (analyticAt_const.mul (hm.comp (analytic_param hz first j q c 1))),?_,?_⟩
  · exact Eventually.of_forall fun x => by
      simp only [atZero,param_base,c,inv_mul_cancel₀ hp.ne',mul_one]
  exact ((continuous_snd.tendsto ((0,z) : ℝ × ℝ)).eventually (lt_mem_nhds hz)).mono
    fun w hw => R.model_difference hw hj c

theorem encode_formula : EncodeFormula := encode_formula_of elementary_powers

theorem short_pairs :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ first : Bool, ∃ J m : ℕ, 0 < J ∧ 4 ≤ m ∧
      (J:ℝ)*m ≤ Real.exp (C*cost n) ∧ ShortPair first n J m := short_pairs_of elementary_powers

end
end SmalePugh.Proof.Kinetics
end

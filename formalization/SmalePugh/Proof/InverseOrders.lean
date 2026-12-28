module

public import SmalePugh.Proof.InversePaths
import Mathlib.Tactic.Linarith

/-!
# Equality of the analytic orders of forward and backward divided displacements
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section


variable {p : Pair} {z : ℂ}

theorem ret_ne_zero (h : z ∈ domain p (-1)) (hz : z ≠ 0) : ret p (-1) z ≠ 0 := by
  intro he
  have h' := (backward_return h).2
  rw [he,J_zero] at h'
  exact hz h'.symm

theorem unit_ne (h : z ∈ domain p (-1)) : unit p z ≠ 0 := by
  by_cases hz : z = 0
  · simp [hz,unit]
  rw [unit,ite_eq_right hz]
  exact div_ne_zero hz (ret_ne_zero h hz)

theorem ret_linear (p : Pair) (z : ℂ) : ret p (-1) z = z * (1+z*DC p z) := by
  rw [ret_eq_linear_quadratic,DC]
  ring

theorem unit_formula (p : Pair) (z : ℂ) : unit p z = (1 + z*DC p z)⁻¹ := by
  by_cases hz : z = 0
  · simp [hz,unit]
  rw [unit,ite_eq_right hz,ret_linear,div_eq_mul_inv,mul_inv,← mul_assoc,mul_inv_cancel₀ hz,one_mul]

theorem analytic_unit (h : z ∈ domain p (-1)) : AnalyticAt ℂ (unit p) z := by
  have ha : AnalyticAt ℂ (fun w => 1+w*DC p w) z :=
    analyticAt_const.add (analyticAt_id.mul (analytic_deflated h))
  have hn : 1+z*DC p z ≠ 0 := by
    have hu := unit_ne h
    rw [unit_formula] at hu
    intro he; rw [he,inv_zero] at hu; exact hu rfl
  rw [funext (unit_formula p)]
  exact ha.inv hn

theorem inverse_unit (h : z ∈ domain p (-1)) :
    I p (ret p (-1) z) = -(unit p z)^2 * DC p z := by
  by_cases hz : z = 0
  · subst z
    rw [ret_zero,I,unit,DC,deflated,mean]
    simp
    ring
  have ht := ret_ne_zero h hz
  rw [I,ite_eq_right ht,(backward_return h).2,DC,deflated,ite_eq_right hz,displacement,
    unit,ite_eq_right hz]
  field_simp
  ring

theorem inverse_zero_iff (h : z ∈ domain p (-1)) (hb : (backward p 1 z).Nonempty) :
    I p z = 0 ↔ DC p z = 0 := by
  by_cases hz : z = 0
  · subst z
    simpa [unit] using congrArg (fun w => w = 0) (inverse_unit (zero_mem (K := ℂ) p (-1)))
  constructor
  · intro he
    have hJ := J_factor p z
    rw [he,mul_zero,add_zero] at hJ
    have hr := (J_closed hb).2
    rw [hJ] at hr
    simp [DC,deflated,hz,displacement,hr]
  · intro he
    have hr := ret_linear p z
    rw [he,mul_zero,add_zero,mul_one] at hr
    simpa [hr,he] using inverse_unit h

theorem inverse_order (h : z ∈ domain p (-1)) (hb : (backward p 1 z).Nonempty) :
    analyticOrderAt (I p) z = analyticOrderAt (DC p) z := by
  have hd : AnalyticAt ℂ (DC p) z := analytic_deflated h
  by_cases he : DC p z = 0
  · have hr := ret_linear p z
    rw [he,mul_zero,add_zero,mul_one] at hr
    have hn : deriv (ret p (-1)) z ≠ 0 := by
      rw [(ret_derivative h).deriv,← Complex.exp_eq_exp_ℂ]
      exact Complex.exp_ne_zero _
    have ha : AnalyticAt ℂ (-(unit p)^2) z := ((analytic_unit h).pow 2).neg
    have he' : I p ∘ ret p (-1) =ᶠ[𝓝 z] -(unit p)^2 * DC p :=
      ((return_open p (-1)).eventually_mem h).mono fun _ hw => inverse_unit hw
    have hc := analyticOrderAt_congr he'
    rw [analyticOrderAt_comp_of_deriv_ne_zero (analytic_ret h) hn,hr,analyticOrderAt_mul ha hd,
      ha.analyticOrderAt_eq_zero.mpr (neg_ne_zero.mpr (pow_ne_zero 2 (unit_ne h))),zero_add] at hc
    exact hc
  rw [hd.analyticOrderAt_eq_zero.mpr he]
  exact (analytic_I hb).analyticOrderAt_eq_zero.mpr (mt (inverse_zero_iff h hb).mp he)

theorem inverse_mass {S : Set ℂ} (hf : S ⊆ domain p (-1))
    (hb : ∀ z ∈ S, (backward p 1 z).Nonempty) : zeros (I p) S = zeros (DC p) S :=
  zeros_congr fun z hz => inverse_order (hf hz) (hb z hz)

end
end SmalePugh.Proof
end

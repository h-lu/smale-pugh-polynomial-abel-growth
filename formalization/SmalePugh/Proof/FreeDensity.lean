module

public import SmalePugh.Proof.AreaForm
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Variations of the Green density preserving the graph restriction
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
namespace SmalePugh.Proof.Lens
open Support Support.Lens
@[expose] public section

variable {α b z : ℝ} {r : ℕ} {a : Fin (r-1) → ℝ} {c d : Coefficients}

def delta (α : ℝ) (n : ℕ) (t z : ℝ) :=
  z^(α-1)*((direction α (n+1)).eval z - ((n:ℝ)+α)*z^n*(t-1/2))

@[fun_prop] theorem delta_cont (α : ℝ) (n : ℕ) (z : ℝ) :
    Continuous (fun t => delta α n t z) := by unfold delta; fun_prop

theorem delta_int (α b : ℝ) (n : ℕ) (z : ℝ) :
    (∫ t in left α b z..right α b z, delta α n t z) =
      slice α b (direction α (n+1)) z := by
  have hc : Continuous (fun t : ℝ => t-1/2) := continuous_id'.sub continuous_const
  unfold delta slice
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub
    (continuous_const.intervalIntegrable _ _) ((continuous_const.fun_mul hc).intervalIntegrable _ _),
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (continuous_id'.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _),intervalIntegral.integral_const,
    integral_id]
  simp only [left,right,smul_eq_mul]
  ring

theorem weight_power (α : ℝ) (n : ℕ) (hz : 0 < z) :
    HasDerivAt (fun y => y^α*y^n) (((n:ℝ)+α)*z^(α-1)*z^n) z := by
  have hn : (n:ℝ)*z^(n-1)*z = (n:ℝ)*z^n := by
    cases n with
    | zero => simp
    | succ n => rw [Nat.add_sub_cancel,pow_succ,mul_assoc]
  convert ((hasDerivAt_id' z).rpow_const (p := α) (Or.inl hz.ne')).mul
    ((hasDerivAt_id' z).pow n) using 1
  simp only [Pi.pow_apply,mul_one,one_mul]
  rw [Real.rpow_sub_one hz.ne']
  have hn' := hz.ne'
  field_simp
  linear_combination -hn

def dS (α a t z : ℝ) (n : ℕ) :=
  a*((2*z-t)*(((n:ℝ)+α)*z^(α-1)*z^n) + 2*(z^α*z^n))

theorem variation_S (α a t : ℝ) (n : ℕ) (hz : 0 < z) :
    HasDerivAt (fun y => y^α*(a*(2*y-t)*y^n)) (dS α a t z n) z := by
  convert ((((hasDerivAt_id' z).const_mul 2).sub_const t).mul (weight_power α n hz)).const_mul a
    using 1
  · funext x; simp only [Pi.mul_apply]; ring
  unfold dS
  ring

theorem delta_eq (α a t : ℝ) (n : ℕ) (hz : 0 < z) :
    z^(α-1)*(a*z^(n+1)) + dS α a t z n = a * delta α n t z := by
  simp only [delta,dS,direction,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_pow,Polynomial.eval_X,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,
    pow_succ]
  rw [Real.rpow_sub_one hz.ne']
  have h := hz.ne'
  field_simp
  ring

theorem vary_density (h : Vary (r := r) a c d) (α t : ℝ) (hz : 0 < z) :
    density α d.R₀ d.S₀ t z = density α c.R₀ c.S₀ t z +
      ∑ i, a i * delta α i.val t z := by
  have hR : HasDerivAt (fun u => val d.R₀ u z)
      (fderiv ℝ (ev c.R₀) (t,z) (1,0)+∑ i, a i*z^(i.val+1)) t := by
    simp_rw [fun u => (h.2.2 u z).1]
    refine (partial_t _ _ _).fun_add (HasDerivAt.fun_sum ?_)
    intro i _
    simpa using (((hasDerivAt_id' t).const_mul (a i)).mul_const (z^(i.val+1)))
  have hS : HasDerivAt (fun y => y^α * val d.S₀ t y)
      (deriv (fun y => y^α*val c.S₀ t y) z + ∑ i, dS α (a i) t z i.val) z := by
    simp_rw [fun y => (h.2.2 t y).2,mul_add,Finset.mul_sum]
    refine (weighted_z c.S₀ α t hz).differentiableAt.hasDerivAt.fun_add
      (HasDerivAt.fun_sum ?_)
    intro i _
    exact variation_S α (a i) t i.val hz
  rw [density,density,hR.deriv,hS.deriv,(partial_t _ _ _).deriv,mul_add,Finset.mul_sum]
  simp_rw [← fun i => delta_eq α (a i) t i.val hz]
  rw [Finset.sum_add_distrib]
  ring

theorem vary_slice (h : Vary (r := r) a c d) (α b : ℝ) (hz : 0 < z) :
    (∫ t in left α b z..right α b z, density α d.R₀ d.S₀ t z) =
      (∫ t in left α b z..right α b z, density α c.R₀ c.S₀ t z) +
      ∑ i, a i * slice α b (direction α (i.val+1)) z := by
  have hc : Continuous (fun t => density α c.R₀ c.S₀ t z) :=
    continuous_iff_continuousAt.mpr fun t => (density_cont α _ _ hz t).comp
      (f := fun u => (u,z)) (continuousAt_id.prodMk continuousAt_const)
  have hc' (i : Fin (r-1)) : Continuous (fun t => a i * delta α i.val t z) :=
    continuous_const.mul (delta_cont _ _ _)
  simp_rw [fun t => vary_density h α t hz]
  rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _)
    ((continuous_finsetSum _ (fun i _ => hc' i)).intervalIntegrable _ _),
    intervalIntegral.integral_finsetSum (f := fun i t => a i*delta α i.val t z)
      (fun i _ => (hc' i).intervalIntegrable _ _)]
  simp only [intervalIntegral.integral_const_mul,delta_int]

end
end SmalePugh.Proof.Lens
end

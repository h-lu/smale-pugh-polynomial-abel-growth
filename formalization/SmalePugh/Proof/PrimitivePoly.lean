module

public import SmalePugh.Proof.BackgroundMass
import Mathlib.Tactic.Linarith

/-!
# Primitives based at a prescribed site and the leading rescaled term
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Nodes
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Polynomial Kinetics

def anti (P : Polynomial ℝ) :=
  ∑ j ∈ Finset.range (P.natDegree+1), C (P.coeff j / ((j+1:ℕ):ℝ)) * X^(j+1)

def integratedAt (P : Polynomial ℝ) (c : ℝ) := anti P - C ((anti P).eval c)

@[simp] theorem anti_derivative (P : Polynomial ℝ) : (anti P).derivative = P := by
  rw [anti,derivative_sum]
  refine Eq.trans ?_ (as_sum_range_C_mul_X_pow P).symm
  apply Finset.sum_congr rfl
  intro j hj
  rw [derivative_C_mul_X_pow,div_mul_cancel₀ _ (by positivity),Nat.add_sub_cancel]

@[simp] theorem deriv_from (P : Polynomial ℝ) (c : ℝ) : (integratedAt P c).derivative = P := by
  simp [integratedAt]

@[simp] theorem eval_from (P : Polynomial ℝ) (c : ℝ) : (integratedAt P c).eval c = 0 := by
  simp [integratedAt]

theorem from_deriv (P : Polynomial ℝ) (c t : ℝ) :
    HasDerivAt (integratedAt P c).eval (P.eval t) t := by
  simpa only [deriv_from] using (integratedAt P c).hasDerivAt t

theorem from_degree (P : Polynomial ℝ) (c : ℝ) :
    (integratedAt P c).natDegree ≤ P.natDegree+1 := by
  have hh := natDegree_derivative (integratedAt P c)
  rw [deriv_from] at hh
  omega

theorem eval_from_integral (P : Polynomial ℝ) (c t : ℝ) :
    (integratedAt P c).eval t = ∫ v in c..t, P.eval v := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => from_deriv P c v)
    (P.continuous.intervalIntegrable _ _),eval_from,sub_zero]

variable {α : Type} {l : Filter α} {P : Polynomial ℝ} {u v : α → ℝ}
    {x : ℝ} {q n : ℕ} {first : Bool}

theorem rescaled_lead (hu : Tendsto u l (𝓝 0)) (hv : Tendsto v l (𝓝 x))
    (hn : ∀ᶠ i in l, u i ≠ 0) (hd : P.natDegree = q) (hq : 0 < q) :
    Tendsto (fun i => u i ^ q * P.eval (v i / u i)) l (𝓝 (P.leadingCoeff*x^q)) := by
  have ht := damped_eval hu hv (P := P.eraseLead)
    (P.eraseLead_natDegree_le.trans_lt (by omega : P.natDegree - 1 < q))
  have he := ht.add ((hv.pow q).const_mul P.leadingCoeff)
  rw [zero_add] at he
  refine he.congr' ?_
  filter_upwards [hn] with i hi
  have hp := congrArg (eval (v i/u i)) P.eraseLead_add_C_mul_X_pow
  rw [eval_add,eval_mul,eval_C,eval_pow,eval_X,hd] at hp
  rw [← hp,mul_add,div_pow]
  field_simp

theorem localQ_exact (p : Data first n q) {D : Tag → ℝ} (hd : Across D) (i : Tag) :
    (localQ p D i).natDegree = q := by
  rw [localQ,tilt_degree _ (across_nonzero hd i),(p.shape _).1]

theorem localQ_lead (p : Data first n q) {D : Tag → ℝ} (hd : Across D) (i : Tag) :
    0 < (localQ p D i).leadingCoeff :=
  profile_lead (tilt_profile (profiles p _) (across_nonzero hd _))

end
end SmalePugh.Proof.Nodes
end

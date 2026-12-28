module

public import SmalePugh.Proof.RationalTime
public import SmalePugh.Proof.RemoveRoot
import Mathlib.Tactic.Linarith

/-!
# Affine changes of the time interval in both directions
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section


variable {K : Type} [RCLike K] {p : Pair} {r : K} {x : ℝ → K}

theorem unit_velocity (p : Pair) (t : ℝ) (z : K) :
    velocity (unitPair p) t z = (2:ℝ) • velocity p (2*t-1) z := by
  simp [velocity,unitPair,toUnit,Polynomial.eval_comp,Algebra.smul_def]
  ring

theorem solves_unit (h : Solves p (-1) 1 r x) :
    Solves (unitPair p) 0 1 r (fun t => x (2*t-1)) := by
  have hm : MapsTo (fun t : ℝ => 2*t-1) (uIcc 0 1) (uIcc (-1) 1) := by
    rw [uIcc_of_le zero_le_one,uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    rintro t ⟨ht,ht'⟩
    exact ⟨by linarith,by linarith⟩
  refine ⟨by simpa using h.1,h.2.1.comp (by fun_prop) hm,fun t ht => ?_⟩
  rw [unit_velocity]
  have hd : HasDerivAt (fun t : ℝ => 2*t-1) 2 t := by
    simpa using ((hasDerivAt_id' t).const_mul 2).sub_const 1
  exact (h.2.2 _ (hm ht)).scomp t hd.hasDerivWithinAt hm

theorem solves_from_unit (h : Solves (unitPair p) 0 1 r x) :
    Solves p (-1) 1 r (fun t => x ((t+1)/2)) := by
  have hm : MapsTo (fun t : ℝ => (t+1)/2) (uIcc (-1) 1) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one,uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    rintro t ⟨ht,ht'⟩
    exact ⟨by linarith,by linarith⟩
  refine ⟨by simpa using h.1,h.2.1.comp (by fun_prop) hm,fun t ht => ?_⟩
  have hd := ((hasDerivAt_id' t).add_const 1).div_const 2
  have h' := (h.2.2 _ (hm ht)).scomp t hd.hasDerivWithinAt hm
  dsimp only at h'
  rw [unit_velocity,show 2*((t+1)/2)-1 = t by ring,smul_smul,one_div,inv_mul_cancel₀
    (by norm_num : (2:ℝ) ≠ 0),one_smul] at h'
  exact h'

theorem unit_domain : r ∈ domain (unitPair p) 0 ↔ r ∈ domain p (-1) :=
  ⟨fun h => ⟨_,solves_from_unit (path_solves h)⟩,fun h => ⟨_,solves_unit (path_solves h)⟩⟩

theorem unit_ret (hr : r ∈ domain p (-1)) : ret (unitPair p) 0 r = ret p (-1) r := by
  have h := (eq_return (solves_unit (path_solves hr))).symm
  simpa [ret,show (2:ℝ) - 1 = 1 by norm_num] using h

theorem unit_order (hr : r ∈ domain p (-1)) :
    analyticOrderAt (deflated (unitPair p) 0) r = analyticOrderAt (deflated p (-1)) r := by
  have he : displacement (unitPair p) 0 =ᶠ[𝓝 r] displacement p (-1) :=
    ((return_open p (-1)).eventually_mem hr).mono fun _ h => congrArg (· - _) (unit_ret h)
  have h := analyticOrderAt_congr he
  rw [displacement_order (unit_domain.mpr hr),displacement_order hr] at h
  split at h
  · exact WithTop.add_left_cancel (show (2:ℕ∞) ≠ ⊤ by simp) h
  simpa using h

theorem unit_closed (p : Pair) : closed (unitPair p) 0 = closed p (-1) := by
  ext z
  simp only [closed,mem_ofPred_eq,unit_domain]
  exact and_congr_right fun hz => by rw [unit_ret hz]

theorem unit_isolated (p : Pair) : isolated (unitPair p) 0 = isolated p (-1) := by
  simp only [isolated,unit_closed]

theorem unit_hyperbolic (p : Pair) (r : ℝ) :
    Hyperbolic (unitPair p) 0 r ↔ Hyperbolic p (-1) r := by
  by_cases hz : r = 0
  · exact iff_of_false (fun h => (hyperbolic_isolated h).2 hz) (fun h => (hyperbolic_isolated h).2 hz)
  rw [hyperbolic_iff_order hz,hyperbolic_iff_order hz,unit_domain]
  exact and_congr_right fun hr => by rw [unit_order hr]

theorem affineTime : AffineTime := by
  intro p
  refine ⟨unit_degree p,unit_rational p,fun _ _ _ => ⟨unit_domain,
    fun hr => ⟨fun _ ht => ?_, unit_ret hr,unit_order hr⟩⟩,unit_isolated p,unit_hyperbolic p⟩
  exact (eq_path (solves_unit (path_solves hr)) (Icc_subset_uIcc ht)).symm

end
end SmalePugh.Proof
end

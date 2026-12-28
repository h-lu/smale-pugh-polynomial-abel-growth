module

public import SmalePugh.Proof.Integral
public import Mathlib.Topology.Algebra.Polynomial

/-!
# The scalar equation on a closed segment

Subtracting two actual trajectories gives a homogeneous linear equation.
This identifies representatives and also gives a formula for the difference
quotient that remains continuous on the diagonal.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace SmalePugh.Proof
@[expose] public section
variable {K : Type} [RCLike K] {a b : ℝ}

namespace Arc

def coeff (a b : ℝ) (p : Polynomial ℝ) : Arc a b K :=
  ⟨fun t => algebraMap ℝ K (p.eval t), by
    rw [RCLike.algebraMap_eq_ofReal]
    exact RCLike.continuous_ofReal.comp (p.continuous.comp continuous_subtype_val)⟩

@[simp] theorem coeff_apply (p : Polynomial ℝ) (t : uIcc a b) :
    coeff (K := K) a b p t = algebraMap ℝ K (p.eval t) := rfl

theorem J_coeff (p : Polynomial ℝ) :
    J (coeff (K := K) a b p) (final a b) = algebraMap ℝ K (∫ t in a..b, p.eval t) := by
  rw [J_eq _ (f := fun t => algebraMap ℝ K (p.eval t)) (fun t => rfl)]
  exact (RCLike.ofRealCLM (K := K)).intervalIntegral_comp_comm
    (p.continuous.intervalIntegrable a b)

def law (A B x : Arc a b K) := A*x^3 + B*x^2

def secant (A B x y : Arc a b K) := A * (x^2 + x*y + y^2) + B * (x+y)

def IVP (A B : Arc a b K) (r : K) (x : Arc a b K) : Prop :=
  x (initial a b) = r ∧ Rate x (law A B x)

variable {A B x y : Arc a b K} {r s : K}

theorem ivp_zero (A B : Arc a b K) : IVP A B 0 0 :=
  ⟨rfl, fun t _ => by
    rw [show law A B 0 = 0 by simp [law]]
    exact hasDerivWithinAt_const _ _ _⟩

theorem IVP.integral (hx : IVP A B r x) : x = const a b r + J (law A B x) := by
  simpa only [hx.1] using hx.2.solution

theorem IVP.of_integral (he : x = const a b r + J (law A B x)) : IVP A B r x := by
  have h : Rate (const a b r + J (law A B x)) (law A B x) :=
    ((rate_const r).add (rate_J _)).congr (zero_add _)
  exact ⟨by rw [he, ContinuousMap.add_apply, const_apply, J_initial, add_zero],
    (congrArg (fun z => Rate z (law A B x)) he).mpr h⟩

theorem IVP.diff (hx : IVP A B r x) (hy : IVP A B s y) (t : uIcc a b) :
    x t - y t = (r - s) * NormedSpace.exp (J (secant A B x y) t) := by
  have hd : Rate (x-y) (secant A B x y * (x-y)) :=
    (hx.2.sub hy.2).congr (by unfold law secant; ring)
  simpa only [ContinuousMap.sub_apply, hx.1, hy.1] using hd.homogeneous t

theorem IVP.unique (hx : IVP A B r x) (hy : IVP A B r y) : x = y := by
  ext t
  apply sub_eq_zero.mp
  rw [hx.diff hy, sub_self, zero_mul]

theorem IVP.factor (hx : IVP A B r x) :
    x = const a b r * E (J (A*x^2 + B*x)) := by
  have hd : Rate x ((A*x^2 + B*x) * x) := hx.2.congr (by unfold law; ring)
  ext t
  rw [hd.homogeneous, hx.1, ContinuousMap.mul_apply, const_apply, E_apply]

/-- Entirely regular expression for the divided displacement, even at zero. -/
def quotient (A B x : Arc a b K) : K :=
  J ((A*x+B) * (E (J (A*x^2+B*x)))^2) (final a b)

theorem IVP.displacement (hx : IVP A B r x) :
    x (final a b) - r = r^2 * quotient A B x := by
  have he : law A B x = r^2 • ((A*x+B) * (E (J (A*x^2+B*x)))^2) := by
    calc
      law A B x = (A*x+B)*x^2 := by unfold law; ring
      _ = _ := by
        nth_rw 2 [hx.factor]
        ext t
        simp only [ContinuousMap.mul_apply, ContinuousMap.smul_apply, smul_eq_mul,
          ContinuousMap.pow_apply, const_apply]
        ring
  have hi := hx.2.integral (final a b)
  rw [he, map_smul, hx.1, ContinuousMap.smul_apply, smul_eq_mul] at hi
  exact hi.symm

theorem quotient_zero (A B : Arc a b K) : quotient A B 0 = J B (final a b) := by
  have h : E (0 : Arc a b K) = 1 := by ext; simp [NormedSpace.exp_zero]
  simp [quotient, h]

theorem ivp_iff_solves (p : Pair) :
    IVP (coeff a b p.1) (coeff a b p.2) r x ↔ Solves p a b r (out x) := by
  constructor
  · intro h
    refine ⟨(out_initial x).trans h.1, (continuous_out x).continuousOn, ?_⟩
    intro t ht
    have h' := h.2 t ht
    rw [out_mem _ ht] at h'
    rw [out_mem x ht]
    exact h'
  · intro h
    refine ⟨(out_initial x).symm.trans h.1, ?_⟩
    intro t ht
    rw [out_mem _ ht]
    have h' := h.2.2 t ht
    rw [out_mem x ht] at h'
    exact h'

theorem ivp_of_solves {p : Pair} {z : ℝ → K} (hz : Solves p a b r z) :
    IVP (coeff a b p.1) (coeff a b p.2) r (restrict hz.2.1) := by
  refine ⟨hz.1, ?_⟩
  intro t ht
  rw [out_mem _ ht]
  exact (hz.2.2 t ht).congr (fun _ hs => out_mem _ hs) (out_mem _ ht)

end Arc

theorem pathUniqueness : Support.PathUniqueness := by
  intro 𝕂 _ p a b r x y hx hy t ht
  exact DFunLike.congr_fun ((Arc.ivp_of_solves hx).unique (Arc.ivp_of_solves hy)) ⟨t, ht⟩

variable {p : Pair} {r : K} {z : ℝ → K}

theorem path_solves (hr : r ∈ domain p a) : Solves p a 1 r (path p a r) := by
  unfold path
  rw [dite_eq_left (show ∃ x, Solves p a 1 r x from hr)]
  exact Classical.choose_spec hr

theorem eq_path (h : Solves p a 1 r z) : EqOn z (path p a r) (uIcc a 1) :=
  pathUniqueness K p a 1 r z _ h (path_solves ⟨z,h⟩)

theorem eq_return (h : Solves p a 1 r z) : z 1 = ret p a r :=
  eq_path h right_mem_uIcc

theorem solves_zero (p : Pair) (a b : ℝ) : Solves p a b (0 : K) (fun _ => 0) :=
  (Arc.ivp_iff_solves p).mp (Arc.ivp_zero _ _)

theorem zero_mem (p : Pair) (a : ℝ) : (0 : K) ∈ domain p a := ⟨_, solves_zero _ _ _⟩

theorem path_zero (p : Pair) (a : ℝ) {t : ℝ} (ht : t ∈ uIcc a 1) :
    path p a (0 : K) t = 0 :=
  (eq_path (solves_zero p a 1) ht).symm

@[simp] theorem ret_zero (p : Pair) (a : ℝ) : ret p a (0 : K) = 0 :=
  path_zero p a right_mem_uIcc

theorem closed_zero (p : Pair) (a : ℝ) : (0 : ℝ) ∈ closed p a :=
  ⟨zero_mem p a, ret_zero p a⟩

theorem path_initial (hr : r ∈ domain p a) : path p a r a = r :=
  (path_solves hr).1

theorem strict_path_order {r s : ℝ} (hr : r ∈ domain p a) (hs : s ∈ domain p a)
    (hrs : r < s) {t : ℝ} (ht : t ∈ uIcc a 1) :
    path p a r t < path p a s t := by
  have h := (Arc.ivp_of_solves (path_solves hs)).diff
    (Arc.ivp_of_solves (path_solves hr)) ⟨t,ht⟩
  rw [← Real.exp_eq_exp_ℝ] at h
  exact sub_pos.mp (h.symm ▸ mul_pos (sub_pos.mpr hrs) (Real.exp_pos _) :
    0 < path p a s t - path p a r t)

theorem solves_sign {r : ℝ} {x : ℝ → ℝ} (hx : Solves p a b r x) (hr : r ≠ 0)
    {t : ℝ} (ht : t ∈ uIcc a b) : 0 < r * x t := by
  have h := (Arc.ivp_of_solves hx).diff (Arc.ivp_zero _ _) ⟨t,ht⟩
  rw [← Real.exp_eq_exp_ℝ, Arc.restrict_apply, ContinuousMap.zero_apply, sub_zero, sub_zero] at h
  rw [show x t = _ from h, ← mul_assoc, ← sq]
  exact mul_pos (sq_pos_of_ne_zero hr) (Real.exp_pos _)

end
end SmalePugh.Proof
end

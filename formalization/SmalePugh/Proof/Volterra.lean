module

public import SmalePugh.Proof.Chart
public import SmalePugh.Proof.Plane
public import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# A Volterra inverse on continuous vector-valued paths

Conjugation by an exponential weight makes the integral operator a
contraction on the full unit interval. Its coefficient can be any
bounded linear map on paths which acts locally at each time.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal unitInterval
namespace SmalePugh.Proof
@[expose] public section

abbrev Curve (E : Type) [TopologicalSpace E] := C(I,E)

namespace Curve
variable {E : Type} [NormedAddCommGroup E]

def out (x : Curve E) : ℝ → E := IccExtend zero_le_one x

@[simp] theorem out_mem (x : Curve E) {t : ℝ} (ht : t ∈ I) :
    out x t = x ⟨t,ht⟩ := IccExtend_of_mem _ x ht

@[fun_prop] theorem continuous_out (x : Curve E) : Continuous (out x) :=
  x.continuous.comp continuous_projIcc

def restrict {x : ℝ → E} (h : ContinuousOn x I) : Curve E :=
  ⟨_,continuousOn_iff_continuous_domRestrict.mp h⟩

variable [NormedSpace ℝ E]

def const : E →L[ℝ] Curve E :=
  LinearMap.mkContinuous
    { toFun := ContinuousMap.const I
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (by intro x; rw [one_mul]; exact (ContinuousMap.norm_le _ (norm_nonneg _)).mpr (fun _ => le_rfl))

@[simp] theorem const_apply (u : E) (t : I) : const u t = u := rfl

def weight (c : ℝ) (x : Curve E) : Curve E :=
  ⟨fun t => Real.exp (c*t) • x t, by fun_prop⟩

@[simp] theorem weight_apply (c : ℝ) (x : Curve E) (t : I) :
    weight c x t = Real.exp (c*t) • x t := rfl

@[simp] theorem weight_inverse (c : ℝ) (x : Curve E) :
    weight (-c) (weight c x) = x := by
  ext t
  simp [smul_smul,← Real.exp_add]

@[simp] theorem weight_inverse' (c : ℝ) (x : Curve E) :
    weight c (weight (-c) x) = x := by simpa using weight_inverse (-c) x

variable [CompleteSpace E]

theorem primitive (x : Curve E) (t : ℝ) :
    HasDerivAt (fun u => ∫ s in (0 : ℝ)..u, out x s) (out x t) t :=
  intervalIntegral.integral_hasDerivAt_right ((continuous_out x).intervalIntegrable _ _)
    (continuous_out x).stronglyMeasurable.stronglyMeasurableAtFilter (continuous_out x).continuousAt

def J : Curve E →L[ℝ] Curve E :=
  LinearMap.mkContinuous
    { toFun := fun g : Curve E =>
        ⟨fun t => ∫ s in (0:ℝ)..(t : ℝ), out g s,
          (continuous_iff_continuousAt.mpr fun u => (primitive g u).continuousAt).comp
            continuous_subtype_val⟩
      map_add' := fun g u => ContinuousMap.ext fun _ =>
        intervalIntegral.integral_add ((continuous_out g).intervalIntegrable _ _)
          ((continuous_out u).intervalIntegrable _ _)
      map_smul' := fun c g => ContinuousMap.ext fun _ =>
        intervalIntegral.integral_smul c (out g) }
    1 (by
      intro g
      apply (ContinuousMap.norm_le _ (by positivity)).mpr
      intro t
      change ‖∫ s in (0:ℝ)..(t : ℝ), out g s‖ ≤ _
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (fun s _ => g.norm_coe_le_norm (projIcc _ _ zero_le_one s))).trans ?_
      rw [mul_comm,sub_zero,abs_of_nonneg t.2.1]
      exact mul_le_mul_of_nonneg_right t.2.2 (norm_nonneg _))

theorem J_apply (x : Curve E) (t : I) :
    J x t = ∫ s in (0:ℝ)..(t : ℝ), out x s := rfl

theorem exp_integral {c : ℝ} (hc : 0 < c) (t : ℝ) :
    (∫ s in (0:ℝ)..t, Real.exp (c*s)) = (Real.exp (c*t) - 1)/c := by
  have he (s : ℝ) :
      HasDerivAt (fun u => Real.exp (c*u)/c) (Real.exp (c*s)) s := by
    simpa [hc.ne'] using ((((hasDerivAt_id' s).const_mul c).exp).div_const c)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => he s)
    ((show Continuous fun s => Real.exp (c*s) by fun_prop).intervalIntegrable _ _)]
  simp [sub_div]

variable {D : Curve E →L[ℝ] Curve E}

omit [CompleteSpace E] in
theorem local_bound (hd : ∀ (x y : Curve E) (t : I), x t = y t → D x t = D y t)
    (x : Curve E) (t : I) : ‖D x t‖ ≤ ‖D‖ * ‖x t‖ := by
  rw [hd x (const (x t)) t rfl]
  refine ((D _).norm_coe_le_norm t).trans ((D.le_opNorm _).trans ?_)
  exact mul_le_mul_of_nonneg_left ((ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    fun _ => le_rfl) (norm_nonneg _)

theorem contracting {c : ℝ} (hc : ‖D‖ < c)
    (hd : ∀ (x y : Curve E) (t : I), x t = y t → D x t = D y t) (v : Curve E) :
    ContractingWith (‖D‖₊ / c.toNNReal)
      (fun x => weight (-c) (v + J (D (weight c x)))) := by
  have hc' : 0 < c := (norm_nonneg D).trans_lt hc
  constructor
  · rw [← NNReal.coe_lt_coe,NNReal.coe_div,NNReal.coe_one,Real.coe_toNNReal _ hc'.le]
    exact (div_lt_one hc').mpr hc
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm,dist_eq_norm,NNReal.coe_div,Real.coe_toNNReal _ hc'.le,coe_nnNorm]
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  rw [ContinuousMap.sub_apply,weight_apply,weight_apply,ContinuousMap.add_apply,ContinuousMap.add_apply,
    ← smul_sub,add_sub_add_left_eq_sub,← ContinuousMap.sub_apply,← map_sub,← map_sub]
  have hu : weight c x - weight c y = weight c (x-y) := by
    ext; simp [smul_sub]
  rw [hu,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le,neg_mul,Real.exp_neg,J_apply]
  let B := ‖D‖ * ‖x-y‖
  have h : ‖∫ s in (0:ℝ)..(t : ℝ), out (D (weight c (x-y))) s‖ ≤
      ∫ s in (0:ℝ)..(t : ℝ), Real.exp (c*s) * B := by
    refine intervalIntegral.norm_integral_le_of_norm_le t.2.1 (Eventually.of_forall ?_)
      ((show Continuous (fun s => Real.exp (c*s)*B) by fun_prop).intervalIntegrable _ _)
    intro s hs
    have hs' : s ∈ I := ⟨hs.1.le,hs.2.trans t.2.2⟩
    rw [out_mem _ hs']
    refine (local_bound hd _ _).trans ?_
    rw [weight_apply,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le,
      ← mul_assoc,mul_comm ‖D‖,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((x-y).norm_coe_le_norm _) (norm_nonneg D)) (Real.exp_pos _).le
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
  rw [intervalIntegral.integral_mul_const,exp_integral hc']
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) hc'.le)
    (show 0 ≤ B by unfold B; positivity)) (by positivity)).trans ?_
  unfold B
  apply le_of_eq
  field_simp

theorem volterra (hd : ∀ (x y : Curve E) (t : I), x t = y t → D x t = D y t) :
    Function.Bijective (fun x => x - J (D x)) := by
  let c := ‖D‖ + 1
  have h := contracting (c := c) (by unfold c; linarith) hd
  constructor
  · intro x y he
    let v := x - J (D x)
    have hf (z : Curve E) (hz : z - J (D z) = v) :
        Function.IsFixedPt (fun w => weight (-c) (v + J (D (weight c w)))) (weight (-c) z) := by
      simp only [Function.IsFixedPt,weight_inverse',← hz,sub_add_cancel]
    have e := congrArg (weight c) ((h v).fixedPoint_unique' (hf x rfl) (hf y he.symm))
    simpa using e
  · intro v
    let x := ContractingWith.fixedPoint _ (h v)
    have he : weight (-c) (v + J (D (weight c x))) = x := (h v).fixedPoint_isFixedPt
    refine ⟨weight c x,sub_eq_iff_eq_add.mpr ?_⟩
    simpa using (congrArg (weight c) he).symm

end Curve
end
end SmalePugh.Proof
end

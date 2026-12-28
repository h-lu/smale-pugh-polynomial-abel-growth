module

public import SmalePugh.Proof.Endpoint
public import SmalePugh.Proof.Flow

/-!
# Joint extension of Abel solutions

The time scale is real even for complex state. For fixed time the
original scalar path equation gives complex analytic dependence.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped unitInterval
namespace SmalePugh.Proof
open Support Support.Flow
@[expose] public section

variable {K P : Type} [RCLike K] [NormedAddCommGroup P] [NormedSpace ℝ P]
  {n d : ℕ} {v : P → Fin n → ℝ} {u : P → Curve ℝ} {p : P}

theorem poly_substitute (hv : AnalyticAt ℝ v p) (hu : AnalyticAt ℝ u p) :
    AnalyticAt ℝ (fun z => ∑ i, Curve.const (v z i) * (u z)^i.val) p := by
  apply Finset.analyticAt_fun_sum
  intro i _
  have hi : AnalyticAt ℝ (fun z => v z i) p :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).analyticAt _).comp hv
  exact ((Curve.const.analyticAt _).comp hi).mul (hu.pow _)

def clockCurve (a b : ℝ) : Curve ℝ :=
  ⟨fun t => stretch a b t,by unfold stretch; fun_prop⟩

theorem analytic_clockCurve (a b : ℝ) : AnalyticAt ℝ (clockCurve a) b := by
  let t : Curve ℝ := ⟨Subtype.val,continuous_subtype_val⟩
  have he : clockCurve a = fun y => t * Curve.const (y-a) + Curve.const a := by
    ext s; rfl
  rw [he]
  have ha : AnalyticAt ℝ (fun y : ℝ => Curve.const (y-a)) b :=
    ((Curve.const (E := ℝ)).analyticAt _).comp (analyticAt_id.sub analyticAt_const)
  exact ((analyticAt_const (v := t)).mul ha).add analyticAt_const

def curveCoeff (K : Type) [RCLike K] (v : Fin n → ℝ) (a b : ℝ) : Curve K :=
  ContinuousLinearMap.compLeftContinuous ℝ I RCLike.ofRealCLM
    (∑ i, Curve.const (v i) * clockCurve a b ^ i.val)

theorem analytic_curveCoeff {y : P → ℝ} (hv : AnalyticAt ℝ v p)
    (hy : AnalyticAt ℝ y p) (a : ℝ) :
    AnalyticAt ℝ (fun z => curveCoeff K (v z) a (y z)) p :=
  ((ContinuousLinearMap.compLeftContinuous ℝ I
    (RCLike.ofRealCLM (K := K))).analyticAt _).comp
      (poly_substitute hv ((analytic_clockCurve a _).comp hy))

theorem curveCoeff_apply (a b : ℝ) (v : Fin n → ℝ) (t : I) :
    curveCoeff K v a b t = algebraMap ℝ K ((poly v).eval (stretch a b t)) := by
  change RCLike.ofRealCLM (K := K) ((∑ i, Curve.const (v i) * clockCurve a b ^ i.val) t) = _
  simp only [ContinuousMap.sum_apply,ContinuousMap.mul_apply,Curve.const_apply,
    ContinuousMap.pow_apply,RCLike.ofRealCLM_apply,RCLike.algebraMap_eq_ofReal,
    poly,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_pow,Polynomial.eval_X]
  rfl

def abelFamily (z : Coeff d × K) : ℝ → K → K := velocity (dataPair z.1)

theorem abel_chart (K : Type) [RCLike K] (d : ℕ) (a : ℝ) :
    Segment.Chart (abelFamily (K := K) (d := d)) Prod.snd a := by
  refine ⟨fun _ _ => analyticAt_snd,fun p b x y hx hy =>
    pathUniqueness K (dataPair p.1) a b p.2 x y hx hy right_mem_uIcc,
    fun z => (z.1.2-a) • (curveCoeff K z.1.1.1.1 a z.1.2 * z.2^3 +
      curveCoeff K z.1.1.1.2 a z.1.2 * z.2^2),?_,?_⟩
  · intro z _
    have ht : AnalyticAt ℝ (fun z : ((Coeff d × K) × ℝ) × Curve K => z.1.2) z :=
      analyticAt_snd.comp analyticAt_fst
    have hp : AnalyticAt ℝ (fun z : ((Coeff d × K) × ℝ) × Curve K => z.1.1.1) z :=
      analyticAt_fst.comp (analyticAt_fst.comp analyticAt_fst)
    have hA := analytic_curveCoeff (K := K) (analyticAt_fst.comp hp) ht a
    have hB := analytic_curveCoeff (K := K) (analyticAt_snd.comp hp) ht a
    exact (ht.sub analyticAt_const).smul
      ((hA.mul (analyticAt_snd.pow 3)).add (hB.mul (analyticAt_snd.pow 2)))
  · intro p b x t
    simp only [ContinuousMap.smul_apply,ContinuousMap.add_apply,ContinuousMap.mul_apply,
      ContinuousMap.pow_apply,curveCoeff_apply,unitRHS,abelFamily,dataPair,velocity]

theorem analytic_initial {v : Coeff d} {a b : ℝ} {r : K} {y : ℝ → K}
    (h : Solves (dataPair v) a b r y) :
    AnalyticAt K (fun s => Segment.endValue abelFamily Prod.snd a ((v,s),b)) r := by
  obtain ⟨u,hu,_,hq⟩ := Arc.analytic_ivp (p := r) analyticAt_const analyticAt_const
    analyticAt_id (Arc.ivp_of_solves h)
  apply (((ContinuousMap.evalCLM K (M := K) (Arc.final a b)).analyticAt _).comp hu).congr
  filter_upwards [hq] with s hs
  exact ((Arc.out_final _).symm.trans
    (Segment.determined (abel_chart K d a).2.1 (p := (v,s))
      ((Arc.ivp_iff_solves _).mp hs)).symm)

theorem abelTubes : AbelTubes := by
  intro K _ d v a b r x hx
  have h := abel_chart K d a
  obtain ⟨V,J,hV,hv,hJ,hc,hs,hd,han,he⟩ := Segment.tubes h (p := (v,r)) hx
  refine ⟨V,J,fun z t => Segment.endValue abelFamily Prod.snd a (z,t),
    hV,hv,hJ,hc,hs,han,Segment.eqOn h.2.1 (p := (v,r)) hx,fun p hp =>
    ⟨(he p hp).1,fun t ht => ⟨(he p hp).2 t ht,?_⟩⟩⟩
  obtain ⟨y,hy⟩ := hd (show (p,t) ∈ V ×ˢ J from ⟨hp,ht⟩)
  exact analytic_initial (v := p.1) hy

end
end SmalePugh.Proof
end

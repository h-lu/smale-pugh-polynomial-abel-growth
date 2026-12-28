module

public import SmalePugh.Proof.Endpoint
import Mathlib.Tactic.FinCases

/-!
# Open tubes of polynomial vector fields
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace SmalePugh.Proof
open Support Support.Flow Support.Planar
@[expose] public section

theorem polynomial_on_paths (f : BiPoly) :
    ∃ G : Curve Plane → Curve ℝ, AnalyticOnNhd ℝ G univ ∧
      ∀ x (t : unitInterval), G x t = MvPolynomial.eval ![(x t).1,(x t).2] f := by
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨fun _ => Curve.const a,fun _ _ => analyticAt_const,fun _ _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨F,hF,hf⟩ := hp
    obtain ⟨G,hG,hg⟩ := hq
    exact ⟨F+G,fun x h => (hF x h).add (hG x h), fun x t => by simp [hf,hg]⟩
  | mul_X p i hp =>
    obtain ⟨F,hF,hf⟩ := hp
    have hi : ∃ L : Plane →L[ℝ] ℝ, ∀ z : Plane, L z = ![z.1,z.2] i := by
      fin_cases i
      · exact ⟨ContinuousLinearMap.fst _ _ _,fun z => rfl⟩
      · exact ⟨ContinuousLinearMap.snd _ _ _,fun z => rfl⟩
    obtain ⟨L,hL⟩ := hi
    let A := ContinuousLinearMap.compLeftContinuous ℝ unitInterval L
    refine ⟨fun x => F x * A x,fun x h => (hF x h).mul (A.analyticAt _),fun x t => ?_⟩
    rw [ContinuousMap.mul_apply,hf,map_mul,MvPolynomial.eval_X,← hL]
    rfl

theorem field_on_paths (f g : BiPoly) :
    ∃ G : Curve Plane → Curve Plane, AnalyticOnNhd ℝ G univ ∧
      ∀ x (t : unitInterval), G x t = field f g (x t) := by
  obtain ⟨F,hF,hf⟩ := polynomial_on_paths f
  obtain ⟨G,hG,hg⟩ := polynomial_on_paths g
  let A := ContinuousLinearMap.compLeftContinuous ℝ unitInterval (ContinuousLinearMap.inl ℝ ℝ ℝ)
  let B := ContinuousLinearMap.compLeftContinuous ℝ unitInterval (ContinuousLinearMap.inr ℝ ℝ ℝ)
  refine ⟨fun x => A (F x) + B (G x),fun x h =>
    ((A.analyticAt _).comp (hF _ h)).add ((B.analyticAt _).comp (hG _ h)),fun x t => ?_⟩
  change (F x t,0) + (0,G x t) = _
  rw [hf,hg]
  simp [field]

def oriented (f g : BiPoly) (σ : ℝ) (z : Plane) := σ • field f g z

variable {f g : BiPoly} {a b σ : ℝ} {u : Plane} {x y : ℝ → Plane}

theorem plane_unique (hx : Follows (fun _ => oriented f g σ) a b u x)
    (hy : Follows (fun _ => oriented f g σ) a b u y) : EqOn x y (uIcc a b) := by
  rcases le_total a b with h | h
  · unfold Follows at hx hy
    rw [uIcc_of_le h] at *
    exact plane_agree hx.2.1 hy.2.1 hx.2.2 hy.2.2 (Or.inl (hx.1.trans hy.1.symm))
  · unfold Follows at hx hy
    rw [uIcc_of_ge h] at *
    exact plane_agree hx.2.1 hy.2.1 hx.2.2 hy.2.2 (Or.inr (hx.1.trans hy.1.symm))

theorem planar_chart (f g : BiPoly) (σ a : ℝ) :
    Segment.Chart (fun _ _ => oriented f g σ) id a := by
  obtain ⟨G,hG,he⟩ := field_on_paths f g
  refine ⟨fun _ _ => analyticAt_id,fun _ _ _ _ hx hy => plane_unique hx hy right_mem_uIcc,
    fun z => (z.1.2 - a) • σ • G z.2,?_,?_⟩
  · intro z _
    have ha : AnalyticAt ℝ (fun z : (Plane × ℝ) × Curve Plane => z.1.2 - a) z :=
      (analyticAt_snd.comp analyticAt_fst).sub analyticAt_const
    have h₁ : AnalyticAt ℝ (fun _ => σ) z := analyticAt_const
    have h₂ : AnalyticAt ℝ (fun z : (Plane × ℝ) × Curve Plane => G z.2) z :=
      (hG _ trivial).comp analyticAt_snd
    exact ha.smul (h₁.smul h₂)
  · intro p b x t
    rw [ContinuousMap.smul_apply,ContinuousMap.smul_apply,he]
    rfl

def evolve (f g : BiPoly) (σ : ℝ) (u : Plane) (t : ℝ) : Plane :=
  Segment.endValue (fun _ _ => oriented f g σ) id 0 (u,t)

theorem evolve_eq (hx : Follows (fun _ => oriented f g σ) 0 b u x) :
    EqOn (evolve f g σ u) x (uIcc 0 b) := Segment.eqOn (planar_chart f g σ 0).2.1 hx

@[simp] theorem evolve_zero (f g : BiPoly) (σ : ℝ) (u : Plane) : evolve f g σ u 0 = u :=
  evolve_eq (follows_point (fun _ => oriented f g σ) 0 u) left_mem_uIcc

theorem evolve_tube (hx : Follows (fun _ => oriented f g σ) 0 b u x) :
    ∃ V J, IsOpen V ∧ u ∈ V ∧ IsOpen J ∧ OrdConnected J ∧ uIcc 0 b ⊆ J ∧
      AnalyticOnNhd ℝ (Function.uncurry (evolve f g σ)) (V ×ˢ J) ∧
      ∀ v ∈ V, ∀ t ∈ J,
        HasDerivAt (evolve f g σ v) (oriented f g σ (evolve f g σ v t)) t := by
  obtain ⟨V,J,hV,hu,hJ,hc,hs,_,han,hd⟩ := Segment.tubes (planar_chart f g σ 0) hx
  exact ⟨V,J,hV,hu,hJ,hc,hs,han,fun v hv => (hd v hv).2⟩

theorem planarTubes : PlanarTubes := by
  intro f g a b u x hx
  have he : oriented f g 1 = field f g := by funext z; simp [oriented]
  have h := planar_chart f g 1 a
  rw [he] at h
  obtain ⟨V,J,hV,hu,hJ,hc,hs,_,han,hd⟩ := Segment.tubes h hx
  exact ⟨V,J,fun v t => Segment.endValue (fun _ _ => field f g) id a (v,t),
    hV,hu,hJ,hc,hs,han,Segment.eqOn h.2.1 hx,fun v hv =>
      ⟨(hd v hv).1,(hd v hv).2,fun y hy => Segment.eqOn h.2.1 hy⟩⟩

end
end SmalePugh.Proof
end

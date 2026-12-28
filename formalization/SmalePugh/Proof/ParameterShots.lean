module

public import SmalePugh.Proof.InverseOrders
import Mathlib.Tactic.Linarith

/-!
# Simultaneous real analyticity in coefficients and in complex initial states
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section


variable {K : Type} [RCLike K] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {a b : ℝ} {p : P} {A B : P → Arc a b K} {r : P → K} {x : Arc a b K}

theorem Arc.parameter_ivp (ha : AnalyticAt ℝ A p) (hb : AnalyticAt ℝ B p)
    (hr : AnalyticAt ℝ r p) (hx : IVP (A p) (B p) (r p) x) :
    ∃ u : P → Arc a b K, AnalyticAt ℝ u p ∧ u p = x ∧
      ∀ᶠ q in 𝓝 p, IVP (A q) (B q) (r q) (u q) := by
  let v := fun q => (A q,B q,r q)
  have hv : AnalyticAt ℝ v p := ha.prod (hb.prod hr)
  obtain ⟨u,hu,he,hq⟩ := analytic_ivp (p := v p) (A := Prod.fst)
    (B := fun t => t.2.1) (r := fun t => t.2.2) analyticAt_fst
    (analyticAt_fst.comp analyticAt_snd) (analyticAt_snd.comp analyticAt_snd) hx
  exact ⟨u ∘ v,hu.restrictScalars.comp hv,he,hv.continuousAt.tendsto.eventually hq⟩

theorem Arc.parameter_quotient {u : P → Arc a b K} (ha : AnalyticAt ℝ A p)
    (hb : AnalyticAt ℝ B p) (hu : AnalyticAt ℝ u p) :
    AnalyticAt ℝ (fun q => quotient (A q) (B q) (u q)) p := by
  let v := fun q => (A q,B q,u q)
  have hv : AnalyticAt ℝ v p := ha.prod (hb.prod hu)
  have h := analytic_quotient (p := v p) (A := Prod.fst)
    (B := fun t => t.2.1) (u := fun t => t.2.2) analyticAt_fst
    (analyticAt_fst.comp analyticAt_snd) (analyticAt_snd.comp analyticAt_snd)
  exact h.restrictScalars.comp hv

theorem analytic_coeff {n : ℕ} (a b : ℝ) {v : P → Fin n → ℝ} (hv : AnalyticAt ℝ v p) :
    AnalyticAt ℝ (fun y => Arc.coeff (K := K) a b (poly (v y))) p := by
  let L : (Fin n → ℝ) →ₗ[ℝ] Arc a b K :=
    { toFun := fun v => Arc.coeff a b (poly v)
      map_add' := by
        intro u v
        ext t
        simp [poly,Polynomial.eval_finsetSum,add_mul,Finset.sum_add_distrib]
      map_smul' := by
        intro c v
        ext t
        simp [poly,Polynomial.eval_finsetSum,Finset.mul_sum,mul_assoc,Algebra.smul_def] }
  exact ((ContinuousLinearMap.mk L L.continuous_of_finiteDimensional).analyticAt _).comp hv

theorem analytic_shots {d : ℕ} {v : Coeff d × K} {x : ℝ → K}
    (h : Solves (dataPair v.1) a b v.2 x) :
    ∃ u : Coeff d × K → Arc a b K, AnalyticAt ℝ u v ∧
      ∀ᶠ q in 𝓝 v, Arc.IVP (Arc.coeff a b (dataPair q.1).1)
        (Arc.coeff a b (dataPair q.1).2) q.2 (u q) := by
  obtain ⟨u,hu,_,hs⟩ := Arc.parameter_ivp (p := v)
    (analytic_coeff (K := K) a b (analyticAt_fst.comp analyticAt_fst))
    (analytic_coeff a b (analyticAt_snd.comp analyticAt_fst)) analyticAt_snd (Arc.ivp_of_solves h)
  exact ⟨u,hu,hs⟩

theorem joint_inverse {v : Cubics × ℂ} (h : (backward (pair v.1) 1 v.2).Nonempty) :
    AnalyticAt ℝ (fun y : Cubics × ℂ => I (pair y.1) y.2) v ∧
      ∀ᶠ q : Cubics × ℂ in 𝓝 v, (backward (pair q.1) 1 q.2).Nonempty := by
  obtain ⟨_,hx⟩ := h
  obtain ⟨u,hu,hs⟩ := analytic_shots (d := 3) (v := v) (a := 1) (b := -1) hx
  have ha := Arc.parameter_quotient (analytic_coeff (K := ℂ) 1 (-1)
    (analyticAt_fst.comp analyticAt_fst)) (analytic_coeff 1 (-1)
      (analyticAt_snd.comp analyticAt_fst)) hu
  exact ⟨ha.congr (hs.mono fun _ hq => hq.I_eq),
    hs.mono fun q hq => ⟨Arc.out (u q),(Arc.ivp_iff_solves _).mp hq⟩⟩

theorem joint_direct {v : Cubics × ℂ} (h : v.2 ∈ domain (pair v.1) (-1)) :
    AnalyticAt ℝ (fun y : Cubics × ℂ => DC (pair y.1) y.2) v ∧
      ∀ᶠ q : Cubics × ℂ in 𝓝 v, q.2 ∈ domain (pair q.1) (-1) := by
  obtain ⟨u,hu,hs⟩ := analytic_shots (d := 3) (v := v) (path_solves h)
  have ha := Arc.parameter_quotient (analytic_coeff (K := ℂ) (-1) 1
    (analyticAt_fst.comp analyticAt_fst)) (analytic_coeff (-1) 1
      (analyticAt_snd.comp analyticAt_fst)) hu
  exact ⟨ha.congr (hs.mono fun _ hq => hq.deflated_eq),
    hs.mono fun q hq => ⟨Arc.out (u q),(Arc.ivp_iff_solves _).mp hq⟩⟩

end
end SmalePugh.Proof
end

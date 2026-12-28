module

public import SmalePugh.Proof.OrderCompare
import Mathlib.Tactic.Linarith

/-!
# Real and conjugate shots on the entire segment
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section


open scoped ComplexConjugate
variable {p : Pair} {a b : ℝ} {r : ℝ} {z : ℂ}

theorem velocity_complex (p : Pair) (t r : ℝ) :
    ((velocity p t r : ℝ) : ℂ) = velocity p t (r : ℂ) := by
  simp [velocity]

theorem velocity_conj (p : Pair) (t : ℝ) (z : ℂ) :
    conj (velocity p t z) = velocity p t (conj z) := by
  simp [velocity]

theorem solves_complex {x : ℝ → ℝ} (h : Solves p a b r x) :
    Solves p a b (r : ℂ) (fun t => (x t : ℂ)) := by
  refine ⟨by simp [h.1],Complex.continuous_ofReal.comp_continuousOn h.2.1,fun t ht => ?_⟩
  rw [← velocity_complex]
  exact (h.2.2 t ht).ofReal_comp

theorem solves_conj {x : ℝ → ℂ} (h : Solves p a b z x) :
    Solves p a b (conj z) (fun t => conj (x t)) := by
  refine ⟨by simp [h.1],Complex.isometry_conj.continuous.comp_continuousOn h.2.1,fun t ht => ?_⟩
  rw [← velocity_conj]
  exact Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t (h.2.2 t ht)

theorem solves_real {x : ℝ → ℂ} (h : Solves p a b (r : ℂ) x) :
    Solves p a b r (fun t => (x t).re) := by
  have h' := solves_conj h
  rw [Complex.conj_ofReal] at h'
  refine ⟨by simp [h.1],Complex.continuous_re.comp_continuousOn h.2.1,fun t ht => ?_⟩
  have he : ((x t).re : ℂ) = x t :=
    Complex.conj_eq_iff_re.mp (pathUniqueness ℂ p a b _ _ _ h' h ht)
  have hv : (velocity p t (x t)).re = velocity p t (x t).re := by
    rw [← Complex.ofReal_re (velocity p t (x t).re), velocity_complex, he]
  rw [← hv]
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t (h.2.2 t ht)

theorem real_iff : (r : ℂ) ∈ domain p a ↔ r ∈ domain p a :=
  ⟨fun h => ⟨_,solves_real (path_solves h)⟩,fun h => ⟨_,solves_complex (path_solves h)⟩⟩

theorem conj_mem (h : z ∈ domain p a) : conj z ∈ domain p a :=
  ⟨_,solves_conj (path_solves h)⟩

theorem DC_real (h : r ∈ realDomain p) : DC p r = (D p r : ℂ) := by
  have he : ((ret p (-1) r : ℝ) : ℂ) = ret p (-1) (r : ℂ) :=
    eq_return (solves_complex (path_solves h))
  by_cases hr : r = 0
  · simp [hr,D,DC,deflated]
  simp [D,DC,deflated,hr,displacement,he]

theorem DC_conj (h : z ∈ domain p (-1)) : DC p (conj z) = conj (DC p z) := by
  have he : conj (ret p (-1) z) = ret p (-1) (conj z) :=
    eq_return (solves_conj (path_solves h))
  by_cases hz : z = 0
  · simp [hz,DC,deflated]
  simp [DC,deflated,hz,displacement,he]

theorem order_real (h : r ∈ realDomain p) :
    analyticOrderAt (DC p) (r : ℂ) = analyticOrderAt (D p) r := by
  apply order_isometry (g := DC p) Complex.isometry_ofReal (D_analytic p r h) (analytic_deflated (real_iff.mpr h))
  filter_upwards [(return_open p (-1)).eventually_mem h] with s hs
  rw [DC_real hs,Complex.norm_real]

theorem order_conj (h : z ∈ domain p (-1)) :
    analyticOrderAt (DC p) (conj z) = analyticOrderAt (DC p) z := by
  apply order_isometry (f := DC p) (g := DC p) Complex.isometry_conj (analytic_deflated h) (analytic_deflated (conj_mem h))
  filter_upwards [(return_open p (-1)).eventually_mem h] with w hw
  rw [DC_conj hw,Complex.norm_conj]

end
end SmalePugh.Proof
end

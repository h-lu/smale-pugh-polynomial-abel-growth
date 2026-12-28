module

public import SmalePugh.Proof.AbelTubes

/-!
# Polynomial coordinates and the regular divided return
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof
open Support
@[expose] public section

variable {d n : ℕ}

theorem degree_poly (v : Fin (d+1) → ℝ) : (poly v).natDegree ≤ d := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i _
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [Polynomial.natDegree_X_pow]
  omega

theorem poly_entry (v : Fin n → ℝ) (i : Fin n) : (poly v).coeff i.val = v i := by
  simp only [poly,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul_X_pow,Fin.val_inj]
  simp

theorem recover_poly {f : Polynomial ℝ} (h : f.natDegree ≤ d) :
    poly (fun i : Fin (d+1) => f.coeff i.val) = f := by
  ext i
  by_cases ht : i < d+1
  · exact poly_entry _ ⟨i,ht⟩
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((degree_poly _).trans_lt (by omega)),
      Polynomial.coeff_eq_zero_of_natDegree_lt (h.trans_lt (by omega))]

theorem data_injective : Function.Injective (@dataPair d) := by
  intro u v he
  apply Prod.ext
  · funext i
    rw [← poly_entry u.1 i,← poly_entry v.1 i]
    exact congrArg (fun p : Pair => p.1.coeff i.val) he
  · funext i
    rw [← poly_entry u.2 i,← poly_entry v.2 i]
    exact congrArg (fun p : Pair => p.2.coeff i.val) he

theorem coordinates (p : Pair) : DegreeLE p d ↔ ∃! v : Coeff d, dataPair v = p := by
  constructor
  · intro hp
    refine ⟨(fun i => p.1.coeff i.val, fun i => p.2.coeff i.val),?_,?_⟩
    · exact Prod.ext (recover_poly hp.1) (recover_poly hp.2)
    · intro u hu
      exact data_injective (hu.trans (Prod.ext (recover_poly hp.1) (recover_poly hp.2)).symm)
  · rintro ⟨v,rfl,_⟩
    exact ⟨degree_poly _,degree_poly _⟩

theorem poly_coeff_continuous (a b : ℝ) :
    ∃ L : (Fin n → ℝ) →L[ℝ] Arc a b ℝ, ∀ v, L v = Arc.coeff a b (poly v) := by
  let L : (Fin n → ℝ) →ₗ[ℝ] Arc a b ℝ :=
    { toFun := fun v => Arc.coeff a b (poly v)
      map_add' := by
        intro u v
        ext t
        simp [poly,Polynomial.eval_finsetSum,add_mul,Finset.sum_add_distrib]
      map_smul' := by
        intro c v
        ext t
        simp [poly,Polynomial.eval_finsetSum,Finset.mul_sum,mul_assoc] }
  exact ⟨⟨L,L.continuous_of_finiteDimensional⟩,fun _ => rfl⟩

theorem analytic_pair {a : ℝ} {z : Coeff d × ℝ} (hz : z.2 ∈ domain (dataPair z.1) a) :
    {w : Coeff d × ℝ | w.2 ∈ domain (dataPair w.1) a} ∈ 𝓝 z ∧
    AnalyticAt ℝ (fun w : Coeff d × ℝ => ret (dataPair w.1) a w.2) z ∧
    AnalyticAt ℝ (fun w : Coeff d × ℝ => deflated (dataPair w.1) a w.2) z := by
  obtain ⟨L,hL⟩ := poly_coeff_continuous (n := d+1) a 1
  have ha : AnalyticAt ℝ (fun w : Coeff d × ℝ =>
      Arc.coeff (K := ℝ) a 1 (dataPair w.1).1) z := by
    simp only [dataPair,← hL]
    exact (L.analyticAt _).comp (analyticAt_fst.comp analyticAt_fst)
  have hb : AnalyticAt ℝ (fun w : Coeff d × ℝ =>
      Arc.coeff (K := ℝ) a 1 (dataPair w.1).2) z := by
    simp only [dataPair,← hL]
    exact (L.analyticAt _).comp (analyticAt_snd.comp analyticAt_fst)
  obtain ⟨u,hu,_,hq⟩ := Arc.analytic_ivp ha hb analyticAt_snd (Arc.ivp_of_solves (path_solves hz))
  exact ⟨hq.mono fun w hw => ⟨_,(Arc.ivp_iff_solves _).mp hw⟩,
    (((ContinuousMap.evalCLM ℝ (M := ℝ) (Arc.final a 1)).analyticAt _).comp hu).congr
      (hq.mono fun w hw => hw.ret_eq),
    (Arc.analytic_quotient ha hb hu).congr (hq.mono fun _ hw => hw.deflated_eq)⟩

theorem parameterDependence : ParameterDependence := by
  intro d a _
  exact ⟨coordinates,isOpen_iff_mem_nhds.mpr (fun _ hz => (analytic_pair hz).1),
    fun _ hz => (analytic_pair hz).2⟩

end
end SmalePugh.Proof
end

module

public import SmalePugh.Proof.RationalTime
import Mathlib.Tactic.Linarith

/-!
# The weighted normalization and finite coefficient charts
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof
open SmalePugh.Support
@[expose] public section


variable {p : Pair} {s : ℝ}

theorem coeff_attains (f : Polynomial ℝ) : ∃ i, |f.coeff i| = coeffNorm f := by
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i : Fin (f.natDegree+1) => |f.coeff i|)
  exact ⟨i,hi.symm⟩

theorem coeff_nonneg (f : Polynomial ℝ) : 0 ≤ coeffNorm f := by
  obtain ⟨i,hi⟩ := coeff_attains f
  exact (abs_nonneg _).trans_eq hi

theorem coeff_le (f : Polynomial ℝ) (i : ℕ) : |f.coeff i| ≤ coeffNorm f := by
  by_cases hi : i < f.natDegree+1
  · exact Finset.le_sup' (fun j : Fin (f.natDegree+1) => |f.coeff j|)
      (Finset.mem_univ ⟨i,hi⟩)
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),abs_zero]
  exact coeff_nonneg f

theorem coeff_zero (f : Polynomial ℝ) : coeffNorm f = 0 ↔ f = 0 := by
  constructor
  · intro h
    ext i
    simpa using (coeff_le f i).trans_eq h
  rintro rfl
  obtain ⟨i,hi⟩ := coeff_attains (0:Polynomial ℝ)
  simpa using hi.symm

theorem coeff_scalar (f : Polynomial ℝ) (a : ℝ) :
    coeffNorm (Polynomial.C a * f) = |a| * coeffNorm f := by
  obtain ⟨i,hi⟩ := coeff_attains (Polynomial.C a * f)
  obtain ⟨j,hj⟩ := coeff_attains f
  apply le_antisymm
  · rw [← hi,Polynomial.coeff_C_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left (coeff_le f i) (abs_nonneg _)
  rw [← hj,← abs_mul,← Polynomial.coeff_C_mul]
  exact coeff_le _ _

theorem scale_nonneg (p : Pair) : 0 ≤ scale p := (Real.sqrt_nonneg _).trans (le_max_left _ _)

theorem scale_pos (hp : p ≠ 0) : 0 < scale p := by
  by_contra! h
  obtain ⟨ha,hb⟩ := max_le_iff.mp h
  exact hp (Prod.ext ((coeff_zero _).mp ((Real.sqrt_eq_zero (coeff_nonneg _)).mp
    (le_antisymm ha (Real.sqrt_nonneg _)))) ((coeff_zero _).mp (le_antisymm hb (coeff_nonneg _))))

theorem scale_rescale (p : Pair) (s : ℝ) : scale (rescale s p) = scale p / |s| := by
  simp only [scale,rescale,coeff_scalar,abs_inv,abs_pow,one_div,inv_mul_eq_div,
    Real.sqrt_div (coeff_nonneg _),Real.sqrt_sq_eq_abs,abs_abs,max_div_div_right (abs_nonneg s)]

theorem normalize_pair (hp : p ≠ 0) : Normalized (rescale (scale p) p) := by
  rw [Normalized,scale_rescale,abs_of_pos (scale_pos hp),div_self (scale_pos hp).ne']

theorem coeff_poly {n : ℕ} (v : Fin (n+1) → ℝ) : coeffNorm (poly v) = ‖v‖ := by
  apply le_antisymm
  · obtain ⟨i,hi⟩ := coeff_attains (poly v)
    by_cases h : i < n+1
    · rw [← hi,show (poly v).coeff i = v ⟨i,h⟩ from poly_entry _ ⟨i,h⟩]
      exact norm_le_pi_norm v ⟨i,h⟩
    rw [← hi,Polynomial.coeff_eq_zero_of_natDegree_lt ((degree_poly v).trans_lt (by omega)),abs_zero]
    exact norm_nonneg _
  exact (pi_norm_le_iff_of_nonneg (coeff_nonneg _)).mpr fun i => by
    rw [Real.norm_eq_abs,← poly_entry v i]
    exact coeff_le _ _

theorem scale_chart {n : ℕ} (v : Coeff n) :
    scale (dataPair v) = max (Real.sqrt ‖v.1‖) ‖v.2‖ := by
  simp only [scale,dataPair,coeff_poly]

theorem continuous_scale (n : ℕ) : Continuous (fun v : Coeff n => scale (dataPair v)) := by
  simp_rw [scale_chart]
  fun_prop

theorem compact_normalized (n : ℕ) : IsCompact {v : Coeff n | Normalized (dataPair v)} := by
  refine (isCompact_closedBall (0:Coeff n) 1).of_isClosed_subset
    (isClosed_eq (continuous_scale n) continuous_const) ?_
  intro v hv
  rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff]
  rw [mem_ofPred_eq,Normalized,scale_chart] at hv
  obtain ⟨ha,hb⟩ := max_le_iff.mp hv.le
  exact ⟨by nlinarith [Real.sq_sqrt (norm_nonneg v.1),Real.sqrt_nonneg ‖v.1‖],hb⟩

end
end SmalePugh.Proof
end

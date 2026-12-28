module

public import SmalePugh.Proof.WeightedExpansion
public import SmalePugh.Support.Cluster
import Mathlib.Tactic.Linarith

/-!
# The normalized octic and its cubic coefficient constraint
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Weight
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Cub Inverse Polynomial
open scoped ContDiff


def lead (q σ : ℝ) : ℝ := 5*E q σ/8

def read (q σ : ℝ) (v : Weights) := independent (monic q σ v)

def unscale (q σ : ℝ) (t : Weights) : Weights :=
  let b := lead q σ
  let c := 3*t 0/10
  let u := 2*(b*t 1-29*c^2*E q σ/12)
  let a := 2*(b*t 2-c^2*u)
  ![c,u,a,(b*t 3-c*a)/N q,-15*b*t 4/(8*q),-b*t 5/2,-b*t 6/2]

variable {q σ : ℝ}

theorem lead_ne (hq : q ≠ 0) (hσ : σ ∈ signs) : lead q σ ≠ 0 := by
  have := E_ne hq hσ
  unfold lead; positivity

theorem phi_eq (hq : q ≠ 0) (hσ : σ ∈ signs) (v : Weights) :
    phi q σ v = C (lead q σ)*monic q σ v := by
  have he := E_ne hq hσ
  rw [monic,← mul_assoc,← map_mul,lead,show 5*E q σ/8*(8/(5*E q σ)) = 1 by field_simp,
    map_one,one_mul]

theorem read_formula (q σ : ℝ) (v : Weights) :
    read q σ v = fun i => 8/(5*E q σ) *
      ![25*v 0*E q σ/12,v 1/2+29*(v 0)^2*E q σ/12,v 2/2+(v 0)^2*v 1,
        v 0*v 2+N q*v 3,-8*q*v 4/15,-2*v 5,-2*v 6] i := by
  funext i
  simp only [read,independent,monic,phi,coeff_add,coeff_C_mul,coeff_C,coeff_X,coeff_X_pow]
  fin_cases i <;> norm_num

theorem octic_shape (hq : q ≠ 0) (hσ : σ ∈ signs) (v : Weights) :
    (monic q σ v).natDegree = 8 ∧ (monic q σ v).Monic ∧ Relation (monic q σ v) := by
  have he := E_ne hq hσ
  have hd : (monic q σ v).natDegree ≤ 8 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    simp only [monic,phi,coeff_add,coeff_C_mul,coeff_C,coeff_X,coeff_X_pow]
    simp [
      show n ≠ 0 by omega,show 1 ≠ n by omega,show n ≠ 2 by omega,show n ≠ 3 by omega,
      show n ≠ 4 by omega,show n ≠ 5 by omega,show n ≠ 6 by omega,show n ≠ 7 by omega,
      show n ≠ 8 by omega]
  have hl : (monic q σ v).coeff 8 = 1 := by
    simp only [monic,phi,coeff_add,coeff_C_mul,coeff_C,coeff_X,coeff_X_pow]
    norm_num
    exact he
  refine ⟨natDegree_eq_of_le_of_coeff_ne_zero hd (hl ▸ one_ne_zero),
    monic_of_natDegree_le_of_coeff_eq_one _ hd hl,?_⟩
  simp only [Relation,monic,phi,coeff_add,coeff_C_mul,coeff_C,coeff_X,coeff_X_pow]
  norm_num
  field_simp
  ring

theorem rel_ext {p r : Polynomial ℝ}
    (hp : p.natDegree = 8) (hp' : p.Monic) (hpr : Relation p)
    (hr : r.natDegree = 8) (hr' : r.Monic) (hrr : Relation r)
    (he : independent p = independent r) : p = r := by
  have hi (i : Fin 7) := congrFun he i
  have h7 : p.coeff 7 = r.coeff 7 := hi 0
  have h6 : p.coeff 6 = r.coeff 6 := hi 1
  have h5 : p.coeff 5 = r.coeff 5 := by rw [hpr,hrr,h6,h7]
  have h8 : p.coeff 8 = r.coeff 8 := by
    rw [← hp,hp'.coeff_natDegree,hp,← hr,hr'.coeff_natDegree]
  ext n
  by_cases hn : n ≤ 8
  · interval_cases n
    exacts [hi 6,hi 5,hi 4,hi 3,hi 2,h5,h6,h7,h8]
  rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < n),
    coeff_eq_zero_of_natDegree_lt (by omega : r.natDegree < n)]

end
end SmalePugh.Proof.Weight
end

module

public import SmalePugh.Proof.InnerRates
import Mathlib.Tactic.Linarith

/-!
# Shooting through the entire unit interval at small amplitude
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Scales
open SmalePugh.Support
@[expose] public section


open Generic Nodes Polynomial Kinetics Gaps Support.Growth Real

def fullCut : Cut := ⟨1,true,right_mem_Icc.mpr zero_le_one⟩

def inverse (σ u : ℝ) := σ / √u

variable {p : Pair} {x : ℝ} {X : ℝ → ℝ} {r σ c Z : ℝ}

theorem singleton_solution (p : Pair) (x : ℝ) : Solves p 1 1 x (fun _ => x) := by
  refine ⟨rfl,continuousOn_const,?_⟩
  rw [uIcc_self]
  intro t ht
  have he := mem_singleton_iff.mp ht
  subst t
  let v := velocity p 1 x
  have h : HasDerivAt (fun t : ℝ => v*(t-1)+x) v 1 := by
    simpa using ((((hasDerivAt_id' (1:ℝ)).sub_const 1).const_mul v).add_const x)
  apply h.hasDerivWithinAt.congr
  · intro y hy
    rw [mem_singleton_iff.mp hy,sub_self,mul_zero,zero_add]
  simp

theorem full_solution (h : Solves p 0 1 (X 0) X) (hz : 0 < σ*X 0)
    (hr : ∀ t ∈ unitSeg, |X t| < r) :
    Fits p fullCut (inner σ r) (X 0) ∧ gap p fullCut (X 0) = X 1 - X 0 := by
  apply build_fits (u := fun i => if i then X else fun _ => X 0)
  · intro i; cases i
    · exact singleton_solution _ _
    exact h
  · exact hz
  intro i t ht
  cases i
  · exact abs_lt.mp (hr 0 (left_mem_Icc.mpr zero_le_one))
  exact abs_lt.mp (hr _ (by simpa [fullCut,Cut.a,Cut.b,edge,uIcc_of_le zero_le_one] using ht))

theorem inverse_strict (hσ : σ ∈ signs) :
    StrictMonoOn (fun u => -σ * inverse σ u) (Ioi 0) := by
  intro x hx y hy h
  dsimp only
  rw [neg_mul,neg_mul,neg_lt_neg_iff,inverse,inverse,← mul_div_assoc,← mul_div_assoc,sq_sign hσ]
  exact one_div_lt_one_div_of_lt (sqrt_pos.mpr hx) (sqrt_lt_sqrt (show 0 ≤ x from le_of_lt hx) h)

theorem inverse_solves (hσ : σ ∈ signs) (hx : ∀ t ∈ unitSeg, 0 < X t)
    (hd : Derives X (fun t => drift p σ t (X t)) unitSeg) :
    Solves p 0 1 (inverse σ (X 0)) (fun t => inverse σ (X t)) := by
  have h (t) (ht : t ∈ unitSeg) :
      HasDerivWithinAt (fun t => inverse σ (X t))
        (velocity p t (inverse σ (X t))) unitSeg t := by
    have hp := hx t ht
    have hq := sqrt_pos.mpr hp
    convert (((hd t ht).sqrt hp.ne').inv hq.ne').const_mul σ using 1
    · ext; simp [inverse,div_eq_mul_inv]
    simp [velocity,inverse,drift]
    rcases sign_cases hσ with rfl|rfl <;> field_simp <;> ring
  rw [Solves,uIcc_of_le zero_le_one]
  exact ⟨rfl,fun t ht => (h t ht).continuousWithinAt,h⟩

theorem inner_test (hσ : σ ∈ signs) (hz : 0 < Z) (hr : 0 < r) (hr' : 1 < r*√Z)
    (hx : ∀ t ∈ unitSeg, Z < X t) (hd : Derives X (fun t => drift p σ t (X t)) unitSeg)
    (hc : 0 < c*(X 1-X 0)) :
    Fits p fullCut (inner σ r) (inverse σ (X 0)) ∧
      0 < (c * -σ) * gap p fullCut (inverse σ (X 0)) := by
  have hp (t) (ht : t ∈ unitSeg) := hz.trans (hx t ht)
  have h₀ := hp _ (left_mem_Icc.mpr zero_le_one)
  have h₁ := hp _ (right_mem_Icc.mpr zero_le_one)
  have hh : 0 < σ*inverse σ (X 0) := by
    rw [inverse,← mul_div_assoc,sq_sign hσ]
    exact div_pos one_pos (sqrt_pos.mpr h₀)
  have hu (t) (ht : t ∈ unitSeg) : |inverse σ (X t)| < r := by
    have ht' := sqrt_pos.mpr (hp _ ht)
    rw [inverse,abs_div,sign_abs hσ,abs_of_pos ht',div_lt_iff₀ ht']
    exact hr'.trans (mul_lt_mul_of_pos_left (sqrt_lt_sqrt hz.le (hx t ht)) hr)
  obtain ⟨hf,hg⟩ := full_solution (X := fun t => inverse σ (X t)) (inverse_solves hσ hp hd) hh hu
  rw [hg]
  exact ⟨hf,signed_strict (inverse_strict hσ) h₁ h₀ hc⟩

end
end SmalePugh.Proof.Scales
end

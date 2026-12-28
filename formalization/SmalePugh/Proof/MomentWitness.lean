module

public import SmalePugh.Proof.SampleSigns
import Mathlib.Tactic.Linarith

/-!
# From a finite integer certificate to data for a signed Abel perturbation
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Sample
open SmalePugh.Support
@[expose] public section

open Polynomial Moments


def Witness (d : ℕ) : Prop :=
  ∃ q : Pair, ∃ v : ℤ, (∀ ε, DegreeLE (perturb q ε) d) ∧ ends (-1) q.1 ∧
    ∀ i ≤ 2*d-2, allowed (-1) q (node i) ∧ 0 < signAt v i * radical (-1) q (node i)

def dataOK (d : ℕ) (P b : List ℤ) (D v : ℤ) : Prop :=
  P.length ≤ d+2 ∧ b.length ≤ d+1 ∧ 0 < D ∧ |v| = 1 ∧
    ival (-1) P = 0 ∧ ival 1 P = 0 ∧ size P ≤ 2^20*D ∧ size b ≤ 2^24*D

instance (d : ℕ) (P b : List ℤ) (D v : ℤ) : Decidable (dataOK d P b D v) := by
  unfold dataOK; infer_instance

theorem certify {L : ℤ} {w : List ℤ} (hw : allBelow (iq L w) 208 = true)
    (hl : 0 < L) {d : ℕ} (hd : d ≤ 12) {P b : List ℤ} {D v : ℤ}
    (h : dataOK d P b D v) (ht : allBelow (test L w P b D v) (2*d-2+1) = true) :
    Witness d := by
  obtain ⟨hp,hb,hD,hv,hn,he,h₁,h₂⟩ := h
  refine ⟨pairAt P b D,v,?_,?_,fun i hi =>
    sample_sign hw hl (by omega) (by omega) hD h₁ h₂ hv (by omega)
      ((allBelow_iff _ _).mp ht i (by omega))⟩
  · intro ε
    refine ⟨(natDegree_derivative_le _).trans (Nat.sub_le_of_le_add ?_),
      (natDegree_C_mul_le _ _).trans ((natDegree_C_mul_le _ _).trans
        ((form_deg b).trans (by omega)))⟩
    exact (natDegree_C_mul_le _ _).trans ((form_deg P).trans (by omega))
  have hn' : (form P).eval (-1:ℝ) = 0 := by simpa [hn] using form_eval (-1) P
  have he' : (form P).eval (1:ℝ) = 0 := by simpa [he] using form_eval 1 P
  simp [ends,pairAt,hn',he']

end
end SmalePugh.Proof.Sample
end
